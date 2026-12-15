"use strict";

const RELEASE_LINK = Uint8Array.of(0xf3, 0x42, 1);
const EPOCH = Date.UTC(2000, 0, 1);
const PAGES = ["时钟月历", "月历", "图片日历", "自定义图片", "自定义页面", "自定义页面", "自定义图片日历", "纯时钟", "", "API 数据"];
const SET_PAGE = 2, PURE_CLOCK_PAGE = 7;
const IMAGE_START = 5, IMAGE_DATA = 6, IMAGE_END = 7, IMAGE_ABORT = 8;
const CLOCK_CONFIG = 9, RATE_FLAG = 65536, RATE_NOMINAL = 31250, RATE_LIMIT = 1024;
const SCREEN_HEALTH = 1000;
const FINE_FIRST = 896, FINE_ZERO = 928, FINE_END = 960;
const SHIFT_FIRST = 1024, SHIFT_ZERO = 1232, SHIFT_END = 1440;
const SYNC_BOUND = 0.50, LEGACY_SYNC_BOUND = 1.50;
const BLE_WRITE_TIMEOUT_MS = 8000;
class ClockPrecisionWarning extends Error {}
const DISCOVER = 10, FLEET = 0x10, ADDRESSED = 0x20;
const OBSERVE_OPTIONS = [60, 360, 720, 1440];
const REFRESH_SCHEDULES = new Map([[1440, "每天（设备午夜）"], [180, "每 3 小时（设备整点）"]]);
const DEFAULT_OBSERVE_MINUTES = 360;
const MINUTE_MS = 60000;
const DAY_MS = 24 * 60 * MINUTE_MS;
const imageCommand = op => op >= IMAGE_START && op <= IMAGE_ABORT;
const GALLERY = [
    {id: "mist-ridge", title: "云岫"},
    {id: "headland", title: "岬角灯塔"},
    {id: "moon-cranes", title: "月下飞鹤"},
    {id: "bamboo-rain", title: "竹影"},
    {id: "snow-deer", title: "雪林鹿影"},
    {id: "desert-dunes", title: "沙丘远行"},
    {id: "coffee-hour", title: "咖啡一刻"},
    {id: "mountain-train", title: "山间列车"},
];

function checksum(bytes, count = 14, crc = 0xffff) {
    for (const byte of bytes.subarray(0, count)) {
        crc ^= byte << 8;
        for (let i = 0; i < 8; i++) crc = ((crc << 1) ^ (crc & 0x8000 ? 0x1021 : 0)) & 0xffff;
    }
    return crc;
}

function frameChecksum(bytes) {
    return checksum(bytes, bytes.length - 2);
}

function requestPacket(op, token, argument, pixels, target) {
    const bytes = new Uint8Array(op & FLEET ? 20 : 16);
    const view = new DataView(bytes.buffer);
    bytes.set([0x72, 1, op]);
    view.setUint32(3, token, true);
    if (pixels) {
        bytes[1] = pixels[7];
        bytes.set(pixels.subarray(0, 7), 7);
    } else {
        view.setUint32(7, argument, true);
    }
    if (bytes.length === 20) view.setUint32(14, target, true);
    view.setUint16(bytes.length - 2, frameChecksum(bytes), true);
    return bytes;
}

const $ = selector => document.querySelector(selector);
let device, characteristic, pending;
let relayReady = false;
let bridgeRevision = 0;
let bridgePreemptsDiscover = false;
let bridgeBusy = false;
let bridgeOpening;
let targetState = "missing";
const targets = new Map();
const foundTargets = new Set();
const LAST_RELAY = "stellar-last-relay";
const VAULT_KEY = "stellar-calibration-vault:v1";
const MIN_RATE_MV = 2500;
let autoRoundRunning = false;
class RateDeferred extends ClockPrecisionWarning {}
const AUTO_CAL_KEY = "stellar-auto-cal:v1";
const AUTO_INTERVAL_OPTIONS = [60, 180, 360];
const AUTO_STABLE_OPTIONS = [12, 24, 48];
const calibrationVault = new Map();
let autoCal = {
    enabled: false,
    intervalMinutes: 180,
    stableHours: 24,
    nextRoundAt: 0,
    roundCount: 0,
    lastRunAt: 0,
};
let wakeLockSentinel = null;
let directoryBridge = "";
let scanFinished = false;
let storageUnavailable = false;
let activeTarget = 0;
let uploading = false;
let clockBusy = false;
let activeClockButton = null;
let batchSyncing = false;
let batchStepLabel = "", batchDone = 0, batchTotal = 0;
const batchStates = new Map();
let clockInfo, observation;
let queuedPage, clockOnly = false;
let observationMinutes = DEFAULT_OBSERVE_MINUTES;
let retryObservationAt = 0;
let preparedImage;
let imagePreparation = 0;
let selectedArtwork;

function status(selector, message, error = false) {
    const element = $(selector);
    element.textContent = message;
    element.classList.toggle("error", error === true);
    element.classList.toggle("warning", error === "warning");
}

function show(message, error = false, selector = "#message", targetId = activeTarget) {
    status(selector, message, error);
    const line = document.createElement("li");
    const target = targetId && selector !== "#bridge-status" ? screenName(targetId) + " · " : "";
    line.textContent = new Date().toLocaleTimeString() + "  " + target + message;
    line.classList.toggle("error", error);
    $("#log").prepend(line);
    if ($("#log").children.length > 30) $("#log").lastElementChild.remove();
}

function showClockProgress(label, value, max = 1) {
    $("#clock-progress-panel").hidden = !label;
    $("#clock-observation").textContent = label;
    const bar = $("#clock-progress");
    if (value === undefined) {
        bar.removeAttribute("value");
    } else {
        bar.max = max;
        bar.value = value;
    }
    const fleetPanel = $("#fleet-sync-panel");
    if (fleetPanel) {
        const showFleet = batchSyncing && !!label;
        fleetPanel.hidden = !showFleet;
        if (showFleet) {
            const text = $("#fleet-sync-text");
            if (text) text.textContent = batchStepLabel ? `${batchStepLabel} · ${label}` : label;
            const fleetBar = $("#fleet-sync-bar");
            if (fleetBar) {
                fleetBar.max = batchTotal || 1;
                fleetBar.value = batchDone;
            }
        }
    }
}

function showObservationProgress(now) {
    if (!observation) return showClockProgress("");
    const due = Math.max(observation.nextAt, retryObservationAt);
    const remaining = Math.max(0, Math.ceil((due - now) / 1000));
    const total = Math.max(1, due - observation.at + (4 - observation.points.length) * observation.step);
    const countdown = `${Math.floor(remaining / 60)} 分 ${String(remaining % 60).padStart(2, "0")} 秒`;
    const label = (observation.waiting ? "等待写入 · 继续采样" :
        (observation.review ? "只读复核" : "走时校准") + " · " + observation.points.length + "/5") + " · " + (remaining ?
        (retryObservationAt > observation.nextAt ? `自动复测将在 ${countdown} 后重试` : `观测中 · ${countdown} 后复测`) :
        "可以继续采样。");
    showClockProgress(label, Math.min(total, Math.max(0, now - observation.at)), total);
}

function buttons() {
    $("#scan-bridge").hidden = !!characteristic;
    $("#scan-bridge").disabled = bridgeBusy;
    $("#scan-bridge").textContent = device ? "选择其他转发屏" : "选择并连接转发屏";
    $("#scan-bridge").classList.toggle("primary", !device);
    $("#connect").hidden = !device || !!characteristic;
    $("#connect").disabled = bridgeBusy;
    $("#disconnect").hidden = !characteristic && !bridgeOpening;
    $("#disconnect").disabled = (bridgeBusy && !bridgeOpening) || !!bridgeOpening?.signal.aborted;
    $("#disconnect").textContent = bridgeOpening ? "取消连接" : "断开连接";
    $("#check-bridge").hidden = !characteristic;
    $("#check-bridge").disabled = !characteristic || bridgeBusy || !!pending || uploading || clockBusy;
    const ready = relayReady && !bridgeBusy && !pending && !uploading && !clockBusy && targetState !== "checking";
    $("#scan-target").disabled = !ready;
    $("#scan-target").textContent = relayReady && bridgeRevision < 6 ? "查找旧版屏幕" : "搜索附近屏幕";
    $("#sync-all-targets").hidden = !targets.size;
    $("#sync-all-targets").disabled = !ready || bridgeRevision < 6 || !targets.size;
    $("#sync-all-targets").textContent = batchSyncing ? `正在校时 (${Math.min(batchDone + 1, batchTotal)}/${batchTotal})…` : "一键全部屏幕校时";
    const fleetCalReady = ready && bridgeRevision >= 6 && targets.size > 0;
    const autoToggle = $("#auto-toggle");
    if (autoToggle) {
        autoToggle.disabled = !autoCal.enabled && !fleetCalReady;
        autoToggle.textContent = autoCal.enabled ? "停止自动校准" : "开启自动校准";
        autoToggle.classList.toggle("primary", !autoCal.enabled);
    }
    const autoRunNow = $("#auto-run-now");
    if (autoRunNow) autoRunNow.disabled = !fleetCalReady;
    const autoInterval = $("#auto-interval");
    if (autoInterval) autoInterval.disabled = batchSyncing;
    const autoStable = $("#auto-stable-hours");
    if (autoStable) autoStable.disabled = batchSyncing;
    const vaultRestorable = restorableVaultIds();
    const restoreAllBtn = $("#vault-restore-all");
    if (restoreAllBtn) restoreAllBtn.disabled = !ready || bridgeRevision < 6 || !vaultRestorable.length;
    const exportBtn = $("#vault-export");
    if (exportBtn) exportBtn.disabled = !calibrationVault.size;
    const vaultBody = $("#vault-body");
    if (vaultBody) {
        for (const button of vaultBody.querySelectorAll("[data-vault-apply]")) {
            const id = Number(button.dataset.vaultApply);
            const entry = calibrationVault.get(id);
            button.disabled = !ready || bridgeRevision < 6 || !entry || !Number.isInteger(entry.period);
        }
        for (const button of vaultBody.querySelectorAll("[data-vault-delete]")) {
            button.disabled = batchSyncing;
        }
    }
    updateAutoCountdown();
    $("#target-result").hidden = targetState === "missing";
    $("#use-target").hidden = bridgeRevision >= 6 || targetState !== "found";
    $("#use-target").disabled = !ready || targetState !== "found";
    for (const button of $("#target-fleet").querySelectorAll("[data-screen-use]")) {
        button.disabled = !ready || bridgeRevision < 6 || Number(button.dataset.screenUse) === activeTarget;
    }
    for (const button of $("#target-fleet").querySelectorAll("[data-screen-remove]")) {
        button.disabled = !!pending || uploading || clockBusy || targetState === "checking";
    }
    const selected = targetState === "selected";
    const remaining = observation ? Math.max(0, Math.ceil((observation.nextAt - Date.now()) / 1000)) : 0;
    $("#read-clock").disabled = !ready || !selected || (remaining > 0 && !observation?.review);
    $("#read-clock").textContent = activeClockButton === "#read-clock" ? "检测中…" :
        observation && !remaining ? "继续采样" : "检测时间偏差";
    $("#sync-only").disabled = $("#sync-clock").disabled = !ready || !selected;
    $("#sync-only").textContent = activeClockButton === "#sync-only" ? "同步中…" : "仅同步时间";
    $("#sync-clock").textContent = activeClockButton === "#sync-clock" ? "校时中…" :
        observation ? "重新校时并观测" :
        clockInfo?.supportsStorage ? "校时并开始观测" : "同步电脑时间";
    const rateReady = ready && selected && clockInfo?.supportsStorage;
    $("#observe-minutes").disabled = !rateReady;
    $("#manual-rate").disabled = !rateReady;
    $("#manual-rate-unit").disabled = !rateReady;
    $("#apply-rate").disabled = !rateReady;
    if (!clockBusy) showObservationProgress(Date.now());
    $("#legacy-refresh").hidden = !!clockInfo?.hourlyOnly;
    $("#refresh-power-help").hidden = !clockInfo?.scheduledRefresh;
    $("#apply-refresh").disabled = !ready || !selected || bridgeRevision < 5 || !!clockInfo?.hourlyOnly;
    $("#refresh-interval").disabled = $("#apply-refresh").disabled;
    const pageReady = selected && !batchSyncing && (ready || (clockBusy && relayReady && !bridgeBusy && !uploading));
    document.querySelectorAll("[data-op]").forEach(button => {
        button.hidden = clockOnly && Number(button.dataset.page) !== PURE_CLOCK_PAGE;
        button.disabled = !pageReady || button.hidden || (button.hasAttribute("data-r3") && bridgeRevision < 3);
    });
    const r2 = bridgeRevision === 2;
    $("#target-help").hidden = selected && !r2 && !storageUnavailable;
    $("#target-help").textContent = storageUnavailable ? "浏览器存储不可用，当前登记只在此页面保留。" :
        r2 ? "这台 4.2 寸转发屏是 R2。纯时钟需要 R3 或更新的转发固件。" :
        bridgeRevision >= 6 ? "搜索会保存有编号的设备。点卡片上的「选用此屏」开始控制。" :
        relayReady ? "旧版转发只返回一条无编号回执。控制前请只给目标旧屏上电。" : "连接 4.2 寸转发屏后，可搜索或选用已保存的屏幕。";
    const imageReady = selected && bridgeRevision >= 3 && !clockOnly;
    $("#image-section").hidden = clockOnly;
    $("#image-help").hidden = imageReady;
    $("#image-help").textContent = r2 ? "这台 4.2 寸转发屏是 R2。传图需要 R3 或更新的转发固件。" :
        "连接 R3 或更新的转发屏并选用 2.9 寸屏后即可上传。";
    $("#image-file").disabled = uploading;
    $("#image-layout").disabled = uploading;
    $("#gallery").querySelectorAll("button").forEach(button => {
        button.disabled = uploading;
        button.setAttribute("aria-pressed", String(button.dataset.art === selectedArtwork?.id));
    });
    $("#upload").disabled = !ready || !imageReady || !preparedImage;
}

function clearTarget() {
    targetState = "missing";
    activeTarget = 0;
    $("#target-label").textContent = "Stellar-L 2.9 寸";
    $("#page").textContent = "—";
    $("#clock").textContent = "—";
    clearClockDetails();
}

function restoreTargets(bridge) {
    directoryBridge = bridge;
    targets.clear();
    foundTargets.clear();
    scanFinished = false;
    if (bridge) {
        try {
            const records = JSON.parse(localStorage.getItem("stellar-screens:" + bridge));
            for (const entry of Array.isArray(records) ? records : []) {
                if (entry && validTarget(entry.id) &&
                    Number.isInteger(entry.page) && entry.page >= 0 && entry.page <= 15 && Number.isFinite(entry.seenAt)) {
                    targets.set(entry.id, {page: entry.page, seenAt: entry.seenAt, health: entry.health || null});
                }
            }
        } catch { /* The next search can rebuild the list. */ }
    }
    renderTargets();
}

function saveTargets() {
    if (!directoryBridge) return;
    try {
        localStorage.setItem("stellar-screens:" + directoryBridge,
            JSON.stringify(Array.from(targets, ([id, record]) => ({id, ...record}))));
        storageUnavailable = false;
    } catch { storageUnavailable = true; }
}

function renderTargets() {
    const fleet = $("#target-fleet");
    const filter = $("#filter-targets");
    filter.hidden = !targets.size;
    const query = filter.value.trim().toLowerCase();
    const cards = document.createDocumentFragment();
    for (const [id, record] of [...targets].sort(([a], [b]) => a - b)) {
        const label = screenName(id);
        if (query && !label.toLowerCase().includes(query) && (!fleetDirectory() || !identityHex(id).includes(query)))
            continue;
        const card = $("#target-card").content.firstElementChild.cloneNode(true);
        const selected = activeTarget === id;
        card.classList.toggle("selected", selected);
        const name = card.querySelector(".screen-name");
        name.textContent = label;
        if (fleetDirectory()) name.title = identityHex(id).toUpperCase();
        const batchNote = batchStates.get(id);
        card.querySelector(".screen-presence").textContent =
            batchNote ? batchNote :
            selected ? targetState === "checking" ? "正在核对" : "正在控制" :
            foundTargets.has(id) ? "已应答" : scanFinished ? "本次未发现" : "已保存";
        bindScreenDetail(card.querySelector(".screen-voltage"), id, "voltage");
        bindScreenDetail(card.querySelector(".screen-state"), id, "state");
        bindScreenDetail(card.querySelector(".screen-next"), id, "next");
        card.querySelector(".screen-page").textContent = PAGES[record.page] || "其它页面";
        card.querySelector(".screen-seen").textContent = new Date(record.seenAt).toLocaleString();
        const use = card.querySelector("[data-screen-use]");
        use.dataset.screenUse = String(id);
        use.textContent = selected ? "当前屏幕" : "选用此屏";
        use.setAttribute("aria-label", `选用 ${screenName(id)}`);
        const remove = card.querySelector("[data-screen-remove]");
        remove.dataset.screenRemove = String(id);
        remove.setAttribute("aria-label", `取消登记 ${screenName(id)}`);
        cards.append(card);
    }
    fleet.replaceChildren(cards);
    fleet.hidden = !fleet.childElementCount;
    $("#target-empty").hidden = !targets.size || !fleet.hidden;
    $("#target-count").textContent = `${targets.size} 台`;
}

$("#filter-targets").addEventListener("input", () => {
    renderTargets();
    buttons();
});

function rememberTarget(id, page) {
    foundTargets.add(id);
    const record = targets.get(id);
    const now = Date.now();
    if (record?.page === page && now - record.seenAt < 1000) return;
    targets.set(id, {...record, page, seenAt: now});
    saveTargets();
    renderTargets();
}

function clearClockDetails() {
    $("#clock-offset").textContent = "—";
    $("#screen-health").textContent = "—";
    $("#clock-quality").textContent = "—";
    $("#refresh-current").textContent = "—";
    $("#rate-current").textContent = "—";
    $("#daily-drift").textContent = "—";
    observationMinutes = DEFAULT_OBSERVE_MINUTES;
    $("#observe-minutes").value = String(observationMinutes);
    $("#manual-rate").value = "";
    clockInfo = observation = undefined;
    queuedPage = undefined;
    clockOnly = false;
    retryObservationAt = 0;
    status("#page-status", "");
    status("#clock-status", "选用 2.9 寸屏后自动校时。");
}

function complete(message, error = false) {
    if (pending?.writing) {
        clearTimeout(pending.timer);
        pending.outcome = {message, error};
        return;
    }
    finishCommand(message, error);
}

function finishCommand(message, error = false) {
    const job = pending;
    if (job) {
        clearTimeout(job.timer);
        clearTimeout(job.writeTimer);
    }
    pending = null;
    try {
        if (message) show(message, error, job?.output, job?.target);
        buttons();
    } finally {
        job?.resolve(!error);
    }
}

function replyTimedOut() {
    const job = pending;
    if (!job) return;
    if (job.op === DISCOVER) {
        if (job.onDiscover) complete("", true);
        else finishSearch(true);
        return;
    }
    const canConfirm = !job.writing && !job.statusOnly && targetState === "selected" && (job.op === 1 || job.op === SET_PAGE);
    complete(job.confirm ? "读回目标状态超时，仍无法确认操作结果。" :
        job.op === 0 && !job.statusOnly ? "搜索超时，未收到 2.9 寸回执。" :
        "未收到 2.9 寸的完成回执，结果待确认。", true);
    if (canConfirm) send(0, 0, "正在读回目标状态…", { confirm: job });
}

function confirmStatus(job, page, seconds) {
    if (job.op === SET_PAGE) {
        const matches = page === job.argument;
        complete("已读回目标状态 · 当前页面是「" + $("#page").textContent + "」。", !matches);
    } else {
        const elapsed = (Date.now() - job.sentAt) / 1000;
        const matches = Math.abs(seconds - job.argument - elapsed) <= 3;
        complete(matches ? "已读回目标时间，与电脑时间相符。" : "已读回目标时间，仍与电脑时间有偏差。", !matches);
    }
}

function fleetDirectory() {
    return directoryBridge.endsWith(":fleet");
}

function validTarget(id) {
    return Number.isInteger(id) && id > 0 && id <= (fleetDirectory() ? 0xffffffff : 8);
}

function identityHex(id) {
    return id.toString(16).padStart(8, "0");
}

function screenCode(id) {
    if (!fleetDirectory()) return `Stellar-L ${String(id).padStart(2, "0")}`;
    return "L" + identityHex(id).slice(-4).toUpperCase();
}

function screenName(id) {
    const code = screenCode(id);
    const alias = calibrationVault.get(id)?.alias?.trim();
    return alias ? `${code} (${alias})` : code;
}

function finishSearch(timedOut = false) {
    scanFinished = !timedOut;
    renderTargets();
    const result = foundTargets.size ? `本次找到 ${foundTargets.size} 台，已保存 ${targets.size} 台。` :
        targets.size ? `本次未收到编号设备应答，已保存的 ${targets.size} 台仍在列表中。` : "本次未收到带编号的屏幕应答。";
    complete(result + (timedOut ? "搜索结束回执超时。" : ""), timedOut || !foundTargets.size);
}

function apiDevice(id = activeTarget) {
    return id ? `stellar-l-${fleetDirectory() ? identityHex(id) : String(id).padStart(2, "0")}` : "stellar-l";
}

function showTargetStatus(page, seconds) {
    $("#page").textContent = PAGES[page] ?? "其它页面 " + page;
    $("#clock").textContent = screenTime(seconds);
}

function screenTime(seconds) {
    return new Date(EPOCH + seconds * 1000).toISOString().slice(0, 19).replace("T", " ");
}

function notified(event) {
    const receivedMono = performance.now();
    const receivedAt = Date.now();
    const raw = event.target.value;
    if (event.target !== characteristic || !pending || pending.sentMono == null || pending.outcome || raw.byteLength !== pending.length) return;
    const bytes = new Uint8Array(raw.buffer, raw.byteOffset, raw.byteLength);
    if (bytes[0] !== 0x72 || bytes[1] !== 1 || raw.getUint16(bytes.length - 2, true) !== frameChecksum(bytes) ||
        raw.getUint32(3, true) !== pending.token || (bytes[2] & 0x3f) !== pending.wireOp) return;
    const id = raw.byteLength === 20 ? raw.getUint32(14, true) : 0;
    if (raw.byteLength === 20 && pending.op !== DISCOVER && id !== pending.target) return;
    if (bytes[2] & 0x40 && bytes[13] === 0x42) {
        if (bytes[11] === 0 && !pending.statusOnly && pending.op < IMAGE_START) show(pending.op === 0 ? "4.2 寸正在搜索，等待目标屏回执。" : "4.2 寸已接收，等待 2.9 寸屏回执。", false, pending.output);
        else if (bytes[11] === 4) complete("4.2 寸正在刷新或转发。等它空闲后再试。", true);
        else if (bytes[11] === 5) replyTimedOut();
        else if (bytes[11] === 6 && pending.op === DISCOVER) {
            if (pending.onDiscover) complete();
            else finishSearch();
        }
        return;
    }
    if (!(bytes[2] & 0x80) || bytes[13] !== 0x29) return;
    if (bytes[11] === 1 && imageCommand(pending.op) && pending.op !== IMAGE_END) {
        complete();
        return;
    }
    const seconds = raw.getUint32(7, true);
    const page = bytes[12] & 0xf;
    if (pending.op === DISCOVER) {
        const discovered = raw.byteLength === 20 ? id : bytes[12] >>> 4;
        if (bytes[11] !== 1 || !validTarget(discovered)) return;
        if (pending.onDiscover) {
            rememberTarget(discovered, page);
            if (pending.onDiscover(discovered, page)) complete();
            return;
        }
        if (foundTargets.has(discovered)) return;
        rememberTarget(discovered, page);
        status("#message", `本次已发现 ${foundTargets.size} 台，仍在搜索…`);
        buttons();
        return;
    }
    if (pending.op === CLOCK_CONFIG) {
        if (pending.argument === SCREEN_HEALTH) {
            if (bytes[11] === 1) pending.onReply?.({
                supplyMv: seconds & 0xffff, rxMv: seconds >>> 16 & 0x7fff, resumed: !!(seconds & 0x80000000), boot: bytes[12] >>> 4
            });
            complete("", bytes[11] !== 1);
            return;
        }
        // Only a target rejection identifies old firmware. Busy or missing replies are inconclusive.
        if (pending.argument === SHIFT_ZERO && bytes[11] === 3) {
            pending.onReply?.({unsupported: true});
            complete();
            return;
        }
        // A confirmed storage rejection leaves the previous period in use.
        // Older screens can still enforce their own voltage limit.
        if (pending.argument >= RATE_FLAG && bytes[11] === 2) {
            pending.onReply?.({storageRejected: true});
            complete("", true);
            return;
        }
        if (bytes[11] === 1) pending.onReply?.({
            period: seconds >>> 16 & 0x7fff, minutes: seconds & 0x7fff,
            supportsStorage: !!(seconds & 0x80000000), stored: !!(seconds & 0x8000),
            hourlyOnly: !!(bytes[12] & 0x80), scheduledRefresh: !!(bytes[12] & 0x40),
            fineShift: !!(bytes[12] & 0x20)
        });
        complete(bytes[11] === 1 ? "" : "屏幕未接受时钟设置。", bytes[11] !== 1);
        return;
    }
    if (pending.target === activeTarget) showTargetStatus(page, seconds);
    if (bytes[11] === 1 && pending.target) rememberTarget(pending.target, page);
    if (bytes[11] === 1 && pending.statusOnly) {
        const rtt = receivedMono - pending.sentMono;
        pending.onReply?.({seconds, phase: bytes[12] >>> 4,
            rtt, started: pending.sentAt, mono: pending.sentMono,
            wallJump: Math.abs(receivedAt - pending.sentAt - rtt) > 125});
        complete();
        return;
    }
    if (bytes[11] === 1 && pending.op === 0) {
        if (pending.confirm) {
            confirmStatus(pending.confirm, page, seconds);
            return;
        }
        targetState = "found";
        complete("已收到一条无编号应答。确认只有目标旧屏上电后，可选用此屏。");
    } else if (bytes[11] === 1 && pending.op === IMAGE_END) {
        complete(bytes[12] & 0x80 ? "图片已暂存，设备整点显示。" : "2.9 寸已确认图片刷新完成。");
    } else if (pending.op === SET_PAGE && clockInfo?.scheduledRefresh && page === PURE_CLOCK_PAGE &&
               ((bytes[11] === 1 && pending.argument === 0) || (bytes[11] === 3 && [1, 2].includes(pending.argument)))) {
        // The clock-only build acknowledges page 0 as page 7 and rejects the other calendar pages.
        clockOnly = true;
        complete("当前为低功耗纯时钟固件，仅支持纯时钟。切换到其他画面需要完整版固件。", true);
    } else if (bytes[11] === 1 && pending.op === SET_PAGE && page !== pending.argument) {
        if (clockInfo?.scheduledRefresh) complete(`设备仍显示「${PAGES[page] || "其它页面"}」，切页未确认。`, true);
        else complete("切页已排队，设备整点切换。");
    } else if (bytes[11] === 1) complete("2.9 寸屏已确认 · " + (PAGES[page] || "其它页面"));
    else if (bytes[11] === 2) complete("2.9 寸已收到命令，面板刷新超时。", true);
    else complete("2.9 寸拒绝命令，状态 " + bytes[11] + "。", true);
}

function validateBridgeConfig(config) {
    if (config.byteLength !== 15 || ![2, 5].includes(config.getUint8(7))) {
        throw new Error("设备已连接，但转发固件型号无法识别。请核对 4.2 寸固件。");
    }
}

function applyBridgeConfig(config) {
    const wasAddressed = bridgeRevision >= 6;
    bridgeRevision = config.getUint8(13);
    const relayCaps = config.getUint8(8);
    bridgePreemptsDiscover = bridgeRevision === 7 && relayCaps !== 0xff && !!(relayCaps & 1);
    relayReady = bridgeRevision >= 2 && bridgeRevision <= 7;
    if (!relayReady || wasAddressed !== (bridgeRevision >= 6)) {
        clearTarget();
        foundTargets.clear();
        scanFinished = false;
        renderTargets();
    }
    if (relayReady) {
        const relay = device.id || device.name;
        const bridge = relay && bridgeRevision === 7 ? relay + ":fleet" : relay;
        if (bridge && bridge !== directoryBridge) {
            clearTarget();
            restoreTargets(bridge);
            try { localStorage.setItem(LAST_RELAY, bridge); } catch { storageUnavailable = true; }
        }
    }
    if (targetState === "missing") {
        status("#message", relayReady ? "可通过 4.2 寸搜索目标屏。" : "4.2 寸需更新到 R2 才能搜索目标屏。");
    }
    show(relayReady ? "4.2 寸蓝牙已连接 · 转发固件 R" + bridgeRevision +
        (bridgePreemptsDiscover ? "（并发校时）" : "") + "。" :
        "4.2 寸蓝牙已连接。请安装支持转发的固件。", !relayReady, "#bridge-status");
}

function clearBridge(message = "蓝牙连接已断开，本次操作未确认。") {
    characteristic?.removeEventListener("characteristicvaluechanged", notified);
    characteristic = null;
    relayReady = false;
    bridgeRevision = 0;
    bridgePreemptsDiscover = false;
    clearTarget();
    foundTargets.clear();
    batchStates.clear();
    scanFinished = false;
    renderTargets();
    finishCommand(pending ? message : "", true);
    status("#message", "连接 4.2 寸后即可搜索。");
}

function disconnected(event) {
    if (event.target !== device || device.gatt.connected || !characteristic) return;
    clearBridge();
    if (!bridgeBusy) openBridge({reconnecting: true});
}

function selectBridge(selected) {
    device?.removeEventListener("gattserverdisconnected", disconnected);
    device = selected;
    device.addEventListener("gattserverdisconnected", disconnected);
    $("#device").textContent = device.name || "OM6626";
    $("#device").hidden = false;
}

async function openBridge({choose = false, reconnecting = false} = {}) {
    if (bridgeBusy || characteristic || (!choose && !device)) return;
    if (typeof StellarBridge === "undefined") {
        show("蓝牙连接没有加载，请刷新控制台。", true, "#bridge-status");
        return;
    }
    if (!navigator.bluetooth || !isSecureContext) {
        show("请用支持网页蓝牙的 Chrome 或 Edge 打开 HTTPS 或本机控制台，再刷新页面。", true, "#bridge-status");
        return;
    }
    bridgeBusy = true;
    buttons();
    try {
        if (choose) {
            status("#bridge-status", "请在浏览器列表选择 E42-Relay 转发屏。");
            selectBridge(await StellarBridge.choose(navigator.bluetooth));
        }
        bridgeOpening = new AbortController();
        buttons();
        const prefix = reconnecting ? "蓝牙断线，正在恢复。 " : "";
        const {control, config} = await StellarBridge.open(device, bridgeOpening.signal,
            stage => status("#bridge-status", prefix + stage));
        validateBridgeConfig(config);
        characteristic = control;
        control.addEventListener("characteristicvaluechanged", notified);
        applyBridgeConfig(config);
    } catch (error) {
        if (!bridgeOpening && error.name === "NotFoundError") {
            status("#bridge-status", device ? "已退出选择。可重新连接原设备。" : "已退出选择。可再次搜索转发屏。");
        } else if (bridgeOpening?.signal.aborted) {
            status("#bridge-status", "已取消连接。");
        } else {
            if (characteristic) clearBridge();
            if (bridgeOpening && device.gatt.connected) device.gatt.disconnect();
            show(StellarBridge.errorMessage(error), true, "#bridge-status");
        }
    } finally {
        bridgeOpening = undefined;
        bridgeBusy = false;
        buttons();
    }
}

$("#scan-bridge").addEventListener("click", () => openBridge({choose: true}));
$("#connect").addEventListener("click", () => openBridge());

$("#disconnect").addEventListener("click", async () => {
    if (bridgeOpening) {
        bridgeOpening.abort();
        status("#bridge-status", "正在取消连接…");
        buttons();
        return;
    }
    if (!characteristic || bridgeBusy) return;
    const selected = device;
    const control = characteristic;
    const release = bridgeRevision >= 5 && !pending && !uploading && !clockBusy;
    bridgeBusy = true;
    clearBridge();
    status("#bridge-status", "正在释放 4.2 寸蓝牙连接…");
    let disconnectListener, timeout;
    try {
        if (release && selected.gatt.connected) {
            await new Promise(resolve => {
                disconnectListener = resolve;
                selected.addEventListener("gattserverdisconnected", disconnectListener, {once: true});
                timeout = setTimeout(resolve, 1200);
                Promise.resolve().then(() => StellarBridge.write(control, RELEASE_LINK)).catch(resolve);
            });
        }
    } finally {
        clearTimeout(timeout);
        if (disconnectListener) selected.removeEventListener("gattserverdisconnected", disconnectListener);
        if (selected.gatt.connected) selected.gatt.disconnect();
        bridgeBusy = false;
        status("#bridge-status", "连接已断开。");
        buttons();
    }
});
$("#check-bridge").addEventListener("click", async () => {
    if (!characteristic || bridgeBusy || pending || uploading || clockBusy) return;
    const control = characteristic;
    bridgeBusy = true;
    buttons();
    let reconnect = false;
    try {
        const config = await control.readValue();
        if (characteristic !== control) throw new DOMException("Bluetooth disconnected during verification", "NetworkError");
        validateBridgeConfig(config);
        applyBridgeConfig(config);
    } catch (error) {
        reconnect = !device.gatt.connected || StellarBridge.isTransient(error);
        clearBridge();
        if (device.gatt.connected) device.gatt.disconnect();
        show(StellarBridge.errorMessage(error), true, "#bridge-status");
    } finally {
        bridgeBusy = false;
        buttons();
    }
    if (reconnect) openBridge({reconnecting: true});
});

function send(op, argument, message, {token, pixels, confirm, statusOnly, onReply, onDiscover, target = activeTarget} = {}) {
    if (!characteristic || !relayReady || bridgeBusy || pending) return Promise.resolve(false);
    const fleet = bridgeRevision === 7;
    const addressed = bridgeRevision === 6;
    if (op === DISCOVER) target = 0;
    if ((addressed || fleet) && op !== DISCOVER && !validTarget(target)) return Promise.resolve(false);
    if (op === 0 && !confirm && !statusOnly) clearTarget();
    token ??= crypto.getRandomValues(new Uint32Array(1))[0] || 1;
    if (addressed) token = ((token & 0x0fffffff) + target * 0x10000000) || 1;
    const wireOp = op | (fleet ? FLEET : addressed ? ADDRESSED : 0);
    const output = op === SET_PAGE || confirm?.op === SET_PAGE ? "#page-status" : imageCommand(op) ? "#upload-status" :
        statusOnly || op === CLOCK_CONFIG ? "#clock-status" : "#message";
    return new Promise(resolve => {
        const timer = setTimeout(replyTimedOut, op === IMAGE_DATA ? 7000 : fleet && op === DISCOVER ? 74000 : 60000);
        const job = pending = {op, wireOp, token, timer, resolve, target,
            confirm, statusOnly, onReply, onDiscover, output, writing: true};
        buttons();
        if (message) show(message, false, output, target);
        const control = characteristic;
        const recoverWrite = () => {
            if (pending !== job) return;
            clearBridge("蓝牙写入未确认。正在重新连接转发屏。");
            if (device.gatt.connected) device.gatt.disconnect();
            openBridge({reconnecting: true});
        };
        job.writeTimer = setTimeout(recoverWrite, BLE_WRITE_TIMEOUT_MS);
        // A radio notification can arrive before the browser resolves the ATT write.
        Promise.resolve().then(() => {
            if (pending !== job) return;
            // Date and RTT start at dispatch, after UI work and the previous ATT write.
            job.sentMono = performance.now();
            job.sentAt = Date.now();
            job.argument = typeof argument === "function" ? argument(job.sentAt, job.sentMono) : argument;
            if (job.argument == null || control !== characteristic) {
                finishCommand("", true);
                return;
            }
            const packet = requestPacket(wireOp, token, job.argument, pixels, target);
            job.length = packet.length;
            return StellarBridge.write(control, packet);
        }).then(() => {
            if (pending !== job) return;
            clearTimeout(job.writeTimer);
            job.writing = false;
            if (job.outcome) finishCommand(job.outcome.message, job.outcome.error);
        }, error => {
            if (pending !== job) return;
            if (StellarBridge.isTransient(error)) recoverWrite();
            else finishCommand(StellarBridge.errorMessage(error), true);
        });
    });
}

$("#scan-target").addEventListener("click", () => {
    batchStates.clear();
    if (bridgeRevision >= 6) {
        foundTargets.clear();
        scanFinished = false;
        renderTargets();
        send(DISCOVER, 0, bridgeRevision === 7 ? "正在搜索附近屏幕，设备会陆续出现…" : "正在搜索附近屏幕，约需 32 秒…");
    } else {
        send(0, 0, "正在通过 2.4 GHz 搜索 2.9 寸…");
    }
});
$("#target-fleet").addEventListener("click", async event => {
    const button = event.target.closest("button");
    if (!button || button.disabled) return;
    if (button.dataset.screenRemove) {
        const id = Number(button.dataset.screenRemove);
        if (activeTarget === id) clearTarget();
        targets.delete(id);
        foundTargets.delete(id);
        saveTargets();
        renderTargets();
        show(`已取消登记 ${screenName(id)}。`);
        buttons();
        return;
    }
    const id = Number(button.dataset.screenUse);
    if (!targets.has(id) || bridgeRevision < 6 || !characteristic || pending || bridgeBusy || uploading || clockBusy) return;
    batchStates.clear();
    const control = characteristic;
    clearTarget();
    activeTarget = id;
    targetState = "checking";
    $("#target-label").textContent = `正在核对 ${screenName(id)}`;
    renderTargets();
    show(`正在读取 ${screenName(id)} 的实机状态…`);
    buttons();
    try {
        await clockStatus();
    } catch {
        if (characteristic !== control || activeTarget !== id) return;
        clearTarget();
        foundTargets.delete(id);
        renderTargets();
        buttons();
        show(`${screenName(id)} 暂无应答。可再次选用或搜索。`, true);
        return;
    }
    if (characteristic !== control || activeTarget !== id) return;
    targetState = "selected";
    $("#target-label").textContent = `正在控制 ${screenName(id)}`;
    renderTargets();
    show(`已选用 ${screenName(id)}。`);
    buttons();
    $("#target-label").focus();
    return runClock(null, () => initializeClock(true));
});
$("#use-target").addEventListener("click", () => {
    if ($("#use-target").disabled || !relayReady || pending) return;
    clearClockDetails();
    targetState = "selected";
    show("已选用单台旧版 Stellar-L，可校时或切换页面。");
    buttons();
    return runClock(null, initializeClock);
});
document.querySelectorAll("[data-op]").forEach(button => button.addEventListener("click", () => {
    if (button.disabled || targetState !== "selected") return;
    const page = Number(button.dataset.page);
    if (!clockBusy) return changePage(page);
    queuedPage = page;
    status("#page-status", `正在校时，通信结束后发送「${PAGES[page]}」。`);
}));

function changePage(page) {
    if (clockOnly) {
        status("#page-status", "当前已显示纯时钟。切换到其他画面需要完整版固件。");
        return;
    }
    return send(SET_PAGE, page, `正在切换到「${PAGES[page]}」，等待 2.9 寸屏回执…`);
}

function localSeconds(stamp) {
    return (stamp - EPOCH) / 1000 - new Date(stamp).getTimezoneOffset() * 60;
}

async function clockStatus() {
    let response;
    if (!await send(0, 0, "", {statusOnly: true, onReply: value => { response = value; }}))
        throw new Error("读不到目标屏时间。");
    return response;
}

function matchingClockSamples(rows, precise) {
    // The first exchange may wait an entire RF sleep cycle. Never use it as a time sample.
    const step = precise ? 1 / 16 : 1;
    const usable = rows.filter(x => !x.wallJump && x.rtt >= 0 && x.rtt <= (precise ? 500 : 1200) &&
        new Date(x.started).getTimezoneOffset() === new Date(x.started + x.rtt).getTimezoneOffset())
        .map(x => {
            const at = x.started + x.rtt / 2;
            return {seconds: x.seconds, at, mono: x.mono + x.rtt / 2, origin: performance.timeOrigin,
                zone: new Date(at).getTimezoneOffset(), rtt: x.rtt, error: step / 2 + x.rtt / 2000,
                offset: x.seconds + (precise ? x.phase * step : 0) + step / 2 - localSeconds(at)};
        }).sort((a, b) => a.rtt - b.rtt).slice(0, 5);
    if (usable.length < 3)
        throw new ClockPrecisionWarning("可用的低延迟回执不足，请靠近转发屏后重试。未使用慢回执校准。");
    const median = a => a.slice().sort((x, y) => x - y)[Math.floor(a.length / 2)];
    const center = median(usable.map(x => x.offset));
    const good = usable.filter(x => x.zone === usable[0].zone &&
        Math.abs(x.offset - center) <= x.error + usable[0].error &&
        Math.abs(x.at - usable[0].at - (x.mono - usable[0].mono)) < 125);
    if (good.length < 3)
        throw new ClockPrecisionWarning("读数不一致，已跳过本次校准。");
    const middle = median(good.map(x => x.offset));
    const chosen = good.find(x => x.offset === middle);
    return {...chosen, samples: good.length};
}

async function measureClock(label = "正在读取屏幕时间") {
    const precise = !!clockInfo?.supportsStorage;
    const count = precise ? 7 : 5;
    const rows = [];
    for (let i = 0; i <= count; ++i) {
        showClockProgress(i ? label + " · " + i + "/" + count : "唤醒目标屏，等待首个回执…", i, count);
        const result = await clockStatus();
        if (i) rows.push(result);
    }
    const sample = matchingClockSamples(rows, precise);
    $("#clock-quality").textContent = sample.samples + " 个有效样本 · 往返 " + Math.round(sample.rtt) +
        " ms · ±" + sample.error.toFixed(2) + " 秒";
    return sample;
}

function displayOffset(sample) {
    const offset = Math.round(sample.offset * 10) / 10;
    const magnitude = Math.abs(offset);
    $("#clock-offset").textContent = offset === 0 ? "约 0 秒" :
        `${offset > 0 ? "快" : "慢"} ${magnitude >= 60 ? Math.floor(magnitude / 60) + " 分 " : ""}${(magnitude % 60).toFixed(1)} 秒`;
}

function logClockReading(sample) {
    displayOffset(sample);
    show(`屏幕读回 ${screenTime(sample.seconds)}，相对电脑${$("#clock-offset").textContent}（±${sample.error.toFixed(1)} 秒）。`,
        false, "#clock-status");
}

function applyClockConfigDisplay(response) {
    const select = $("#refresh-interval");
    const entry = Array.from(select.options).find(option => Number(option.value) === response.minutes);
    if (!entry || !response.period || (response.scheduledRefresh && !REFRESH_SCHEDULES.has(response.minutes)))
        return false;
    for (const option of select.options) {
        const minutes = Number(option.value);
        const label = REFRESH_SCHEDULES.get(minutes);
        option.hidden = option.disabled = response.scheduledRefresh && !label;
        if (label) option.text = response.scheduledRefresh ? label : (minutes === 180 ? "3 小时" : "24 小时");
    }
    select.value = entry.value;
    $("#refresh-current").textContent = response.hourlyOnly ? "定时全刷在设备整点" : entry.text;
    const ppm = Math.round((response.period / RATE_NOMINAL - 1) * 1000000);
    $("#rate-current").textContent = `${ppm > 0 ? "+" : ""}${ppm} ppm${response.stored ? " · 屏幕已保存" : ""}`;
    clockInfo = response;
    return true;
}

function voltage(mv) {
    return Number.isFinite(mv) && mv > 0 ? (Math.floor(mv / 10) / 100).toFixed(2) + " V" : "—";
}

function lowVoltage(health) {
    return [health?.supplyMv, health?.rxMv].some(mv => mv > 0 && mv < MIN_RATE_MV);
}

function writeBlockReason(health, automatic = true) {
    if (lowVoltage(health)) return "电压低于 " + voltage(MIN_RATE_MV);
    if (!clockHealthKey(health)) return "电压未确认";
    if (automatic && health.resumed && !health.boot) return "复位状态未确认";
    return "";
}

async function clockConfig(argument = 0, expectedKey = "") {
    // One gate for every persistent period write, including manual and vault restore.
    // Time corrections and refresh settings are independent of this gate.
    if (argument >= RATE_FLAG) {
        const target = activeTarget, control = characteristic;
        const health = await readScreenHealth();
        if (control !== characteristic || target !== activeTarget) throw new Error("连接已变化，已取消写入。");
        const reason = writeBlockReason(health, !!expectedKey);
        if (reason) throw new RateDeferred(reason + "，未写入补偿。");
        if (expectedKey && clockHealthKey(health) !== expectedKey)
            throw new Error("复位状态已改变，未写入补偿。");
    }
    let response;
    if (!await send(CLOCK_CONFIG, argument, "", {onReply: value => { response = value; }})) {
        if (response?.storageRejected)
            throw new RateDeferred("屏幕拒绝保存补偿，请检查旧固件的电压限制或补偿记录空间");
        throw new Error("无法读取或应用设置。请确认两块屏都已更新。");
    }
    if (!applyClockConfigDisplay(response))
        throw new Error("屏幕返回的时钟设置无效。");
    return response;
}

async function readScreenHealth() {
    if (bridgeRevision !== 7 || !clockInfo?.supportsStorage) return;
    let reading;
    const id = activeTarget, control = characteristic;
    const ok = await send(CLOCK_CONFIG, SCREEN_HEALTH, "", {statusOnly: true, onReply: value => { reading = value; }});
    if (id !== activeTarget || control !== characteristic) return;
    const record = targets.get(id);
    if (!ok || !reading) {
        if (record) {
            record.health = null;
            saveTargets();
            updateScreenDetails();
        }
        $("#screen-health").textContent = "未读到电压";
        return;
    }
    if (record) {
        record.health = {...reading, at: Date.now()};
        saveTargets();
        updateScreenDetails();
    }
    $("#screen-health").textContent = `刷新前 ${voltage(reading.supplyMv)} · 接收时 ${voltage(reading.rxMv)}` +
        (reading.resumed ? " · 曾从复位恢复" : "");
    return reading;
}

function profileKey() {
    const bridge = device.id || device.name;
    return activeTarget ? `stellar-clock-profile:${bridge}:${activeTarget}` : `stellar-clock-profile:${bridge}`;
}

function loadProfile() {
    try { return JSON.parse(localStorage.getItem(profileKey())) || {}; }
    catch { return {}; }
}

function saveProfile(change) {
    try { localStorage.setItem(profileKey(), JSON.stringify({...loadProfile(), ...change})); }
    catch { /* Current settings still apply to the connected screen. */ }
}

function displayDailyDrift(seconds) {
    if (!Number.isFinite(seconds)) {
        $("#daily-drift").textContent = "—";
        return;
    }
    const rounded = Math.round(seconds);
    $("#daily-drift").textContent = rounded ?
        `约${rounded > 0 ? "快" : "慢"} ${Math.abs(rounded)} 秒/天` : "约 0 秒/天";
}

function saveObservation(value) {
    observation = value;
    retryObservationAt = 0;
    saveProfile({observation: value || null});
}

async function runClock(button, work) {
    if (clockBusy || pending || uploading || bridgeBusy || targetState !== "selected" ||
        !characteristic || (button && $(button).disabled)) return;
    clockBusy = true;
    activeClockButton = button;
    try {
        showClockProgress(button === "#sync-only" || button === "#sync-clock" ?
            "正在唤醒 2.9 寸屏，应答后再取电脑时间…" : "正在与 2.9 寸屏通信，等待回执…");
        buttons();
        status("#clock-status", "正在读取 2.9 寸屏…");
        await work();
    } catch (error) {
        status("#clock-status", error.message, error instanceof ClockPrecisionWarning ? "warning" : true);
        if (observation) retryObservationAt = Date.now() + 5 * MINUTE_MS;
    } finally {
        activeClockButton = null;
        clockBusy = false;
        buttons();
        const page = queuedPage;
        queuedPage = undefined;
        if (page !== undefined && targetState === "selected") changePage(page);
    }
}

function clockHealthKey(health) {
    if (!(health?.supplyMv > 0 && health.rxMv > 0)) return "";
    // A legacy sticky reset flag permits read-only estimates, never automatic writes.
    return String(health.boot || 0) + "/" + Number(health.resumed);
}

function newObservation(sample, health, review = false) {
    const step = (review ? DAY_MS : observationMinutes * MINUTE_MS) / 4;
    const healthKey = clockHealthKey(health);
    if (!healthKey) {
        saveObservation(null);
        status("#clock-status", "缺少运行状态，无法建立观测基线。已保留同步时间。", "warning");
        return;
    }
    saveObservation({version: 2, at: sample.at, period: clockInfo.period, stored: clockInfo.stored,
        points: [sample], healthKey, review, step, nextAt: sample.at + step});
    const block = writeBlockReason(health);
    status("#clock-status", block ? block + "，继续观测，暂不写入补偿。" :
        review ? "已开始 24 小时只读复核。复核不会覆盖已保存的补偿。" :
        "已校时并记录第 1 个测量点。收集 5 个一致的测量点后才会保存补偿。");
}

async function beginObservation() {
    const sample = await syncAndReadBack();
    displayDailyDrift(null);
    newObservation(sample, await readScreenHealth());
}

async function initializeClock(statusChecked = false) {
    status("#clock-status", "已选用目标屏，正在自动校时…");
    if (!statusChecked) await clockStatus();
    const profile = loadProfile();
    const current = bridgeRevision >= 5 ? await clockConfig() : null;
    const prior = profile.observation;
    const sample = await syncAndReadBack(prior);
    if (!current?.supportsStorage) {
        status("#clock-status", "已自动校时并读回核对。此版本不支持自动观测。");
        if (current) await restoreRefresh(current, profile);
        return;
    }
    const health = await readScreenHealth();
    observationMinutes = OBSERVE_OPTIONS.includes(profile.observationMinutes) ?
        profile.observationMinutes : DEFAULT_OBSERVE_MINUTES;
    $("#observe-minutes").value = String(observationMinutes);
    await restoreRefresh(current, profile);
    if (prior?.version === 2 && prior.period === current.period && prior.stored === current.stored &&
        prior.healthKey && prior.healthKey === clockHealthKey(health) && prior.points?.length >= 1 &&
        prior.points[0].zone === sample.zone &&
        prior.points.length < 5 && prior.step >= 15 * MINUTE_MS &&
        Date.now() >= prior.at && Date.now() - prior.at <= 7 * DAY_MS) {
        if (sample.shiftSeconds === null) {
            // Absolute sync resets the timer phase. The old and new samples cannot be fitted together.
            newObservation(sample, health, prior.review);
            return;
        }
        saveObservation({...prior, shiftSeconds: (prior.shiftSeconds || 0) + sample.shiftSeconds});
        status("#clock-status", "已自动校时并接续上次观测。");
        return finishObservation(sample, health);
    }
    saveObservation(null);
    if (prior) {
        status("#clock-status", "已自动校时。之前的观测已失效，保留原补偿，请重新开始观测。", "warning");
    } else if (current.stored) {
        status("#clock-status", "已自动校时并读回核对，保留屏内走时补偿。");
    } else if (clockHealthKey(health)) {
        displayDailyDrift(null);
        newObservation(sample, health);
    } else {
        status("#clock-status", "已自动校时。复位状态未确认，已暂停自动观测。", "warning");
    }
}

async function restoreRefresh(current, profile) {
    const preferred = current.scheduledRefresh ? profile.scheduledMinutes : profile.minutes;
    if (!current.hourlyOnly && preferred && preferred !== current.minutes &&
        (!current.scheduledRefresh || REFRESH_SCHEDULES.has(preferred)))
        await clockConfig(preferred);
}

function currentClockSample(sample, now, mono) {
    // Even a good median can precede a final slow read or a suspended tab.
    return mono >= sample.mono && mono - sample.mono <= 4000 &&
        Math.abs(now - sample.at - (mono - sample.mono)) <= 125 &&
        new Date(now).getTimezoneOffset() === sample.zone;
}

async function alignSecondBoundary(rtt, sample) {
    // Only used for legacy targets without relative shift. Keep every sleep <= 300 ms
    // with RF keepalive probes so the 2.9" 1250 ms session never sleeps and sample stays fresh.
    const probeMs = Math.max(50, Math.round(rtt || 80));
    const leadMs = Math.min(350, Math.max(40, Math.round((rtt || 80) * 1.5)));
    for (let step = 0; step < 4; ++step) {
        const rem = ((1000 - (Date.now() % 1000)) + 1000 - leadMs) % 1000;
        if (rem < 25 || rem > 975) return;
        const needKeepalive = rem > 300;
        const slice = needKeepalive ? Math.min(300, Math.max(25, rem - probeMs - 25)) : rem;
        if (sample && performance.now() - sample.mono + slice + (needKeepalive ? probeMs : 0) > 2400) return;
        const t0 = Date.now();
        await new Promise(resolve => setTimeout(resolve, slice));
        // Synthetic test clocks do not advance across setTimeout; leave probe counts unchanged.
        if (Date.now() - t0 < 50) return;
        if (!needKeepalive) return;
        await clockStatus();
    }
}

async function syncAndReadBack(prior = null) {
    const control = characteristic, target = activeTarget;
    showClockProgress("等待目标屏应答，尚未发送时间…");
    let relative = false, fine = false;
    if (bridgeRevision === 7 && clockInfo?.supportsStorage) {
        let capability;
        if (!await send(CLOCK_CONFIG, SHIFT_ZERO, "", {statusOnly: true, onReply: data => { capability = data; }}))
            throw new ClockPrecisionWarning("未能确认屏幕校时能力，未发送时间。请稍后重试。");
        relative = !capability.unsupported;
        fine = relative && !!(capability.fineShift || clockInfo?.fineShift);
    }
    const bound = relative ? SYNC_BOUND : LEGACY_SYNC_BOUND;
    const maxWrites = relative ? 3 : 2;
    let writes = 0, expired = 0, shiftSeconds = 0;
    for (;;) {
        const sample = await measureClock(writes ? "正在读回并验证校时结果" : "正在测量时差和转发延迟");
        if (control !== characteristic || target !== activeTarget) throw new Error("目标屏已切换，请重新校时。");
        if (!currentClockSample(sample, Date.now(), performance.now())) {
            if (++expired <= 2) continue;
            throw new ClockPrecisionWarning("采样已过期，请保持页面在前台重新校时。");
        }
        const needsRefine = writes < maxWrites && (
            fine ? Math.abs(sample.offset) >= Math.max(0.09, sample.error * 0.9) :
            relative ? Math.abs(sample.offset) >= Math.max(0.24, sample.error * 1.1) :
            !writes && Math.abs(sample.offset) >= 0.45
        );
        if (Math.abs(sample.offset) + sample.error <= bound && !needsRefine) {
            logClockReading(sample);
            // Single-screen or batch time sync can occur between two automatic rounds.
            const entry = calibrationVault.get(target);
            if (!autoRoundRunning && entry?.baseline && writes) {
                entry.baseline = shiftSeconds === null ? null :
                    {...entry.baseline, shiftSeconds: (entry.baseline.shiftSeconds || 0) + shiftSeconds};
                if (!entry.baseline && entry.status !== "stabilized") {
                    entry.status = "observing";
                    entry.verifiedHours = 0;
                    entry.residualDrift = null;
                }
                saveVault();
                renderVault();
            }
            return {...sample, shiftSeconds, writes};
        }
        displayOffset(sample);
        if (writes >= maxWrites)
            throw new ClockPrecisionWarning(
                `校时精度暂未确认在 ${bound.toFixed(2)} 秒内（测量不确定度 ±${sample.error.toFixed(2)} 秒）。可继续读时、切页或传图。`);

        // Two bounded relative moves cover a missed wake cycle without encoding a stale date.
        const sixteenths = -Math.round(sample.offset * 16);
        const useFine = fine && sixteenths >= FINE_FIRST - FINE_ZERO &&
            sixteenths <= FINE_END - 1 - FINE_ZERO;
        const quarters = -Math.round(sample.offset * 4);
        const useCoarse = !useFine && relative && quarters >= 2 * (SHIFT_FIRST - SHIFT_ZERO) &&
            quarters <= 2 * (SHIFT_END - 1 - SHIFT_ZERO);
        const shift = useFine || useCoarse;
        const correction = useFine ? FINE_ZERO + sixteenths :
            Math.max(SHIFT_FIRST, Math.min(SHIFT_END - 1, SHIFT_ZERO + quarters));
        const appliedShift = useFine ? sixteenths / 16 : (correction - SHIFT_ZERO) / 4;
        // A bridge ACK is not proof that the target is still listening. Only a
        // matching STATUS response from the selected screen can arm a write.
        showClockProgress("正在确认目标屏在线，随后按电脑当前时间校时…");
        if (!shift && !relative) await alignSecondBoundary(sample.rtt, sample);
        const probe = await clockStatus();
        // A lost ACK must never leave a pre-write observation resumable as if nothing changed.
        if (prior && !writes && target === activeTarget && control === characteristic) saveObservation(null);
        let stale = false, sent;
        const ok = await send(shift ? CLOCK_CONFIG : 1, (now, mono) => {
            const age = mono - probe.mono;
            // Include delayed ATT completion and tab suspension in the guard.
            // The R7 bridge may repeat the same packet for up to 54 seconds.
            if (control !== characteristic || target !== activeTarget || probe.wallJump ||
                probe.rtt < 0 || probe.rtt > 500 || age < probe.rtt || age > 750 ||
                Math.abs(now - probe.started - age) > 125 ||
                !currentClockSample(sample, now, mono)) {
                stale = true;
                return null;
            }
            sent = Math.round(localSeconds(now) + probe.rtt / 2000);
            if (sent < 0 || sent >= 3155760000) {
                stale = true;
                return null;
            }
            return shift ? correction : sent;
        }, "", {statusOnly: true, target});
        if (stale) {
            if (++expired <= 2) continue;
            throw new ClockPrecisionWarning("目标屏应答过慢或电脑时间变化，已取消本次发送。请重新检测。");
        }
        if (!ok) throw new Error("校时未收到完成回执，请先重新检测时间偏差。");
        shiftSeconds = shift && shiftSeconds !== null ? shiftSeconds + appliedShift : null;
        ++writes;
        show(shift ? "目标屏已应答，已按实测时差微调，正在核验。" :
            `目标屏已应答，本次发送的电脑时间为 ${screenTime(sent)}，正在核验。`, false, "#clock-status");
        // Never replay a write. Re-measure first, even after a successful ACK.
    }
}

function clockFit(points) {
    const first = points[0], last = points[points.length - 1];
    const seconds = (last.at - first.at) / 1000;
    const slopes = [];
    for (let i = 0; i < points.length; ++i) {
        const a = points[i];
        if (![a.at, a.offset, a.error, a.mono].every(Number.isFinite) || a.error < 0 || a.error > 0.29 ||
            a.zone !== first.zone || (a.origin === first.origin && Math.abs(a.at - first.at - (a.mono - first.mono)) > 250))
            return null;
        for (const b of points.slice(i + 1)) {
            if (b.at <= a.at) return null;
            slopes.push((b.offset - a.offset) * 1000 / (b.at - a.at));
        }
    }
    slopes.sort((a, b) => a - b);
    const mid = Math.floor(slopes.length / 2);
    const slope = (slopes[mid] + slopes[(slopes.length - 1) >> 1]) / 2;
    if (!Number.isFinite(slope) || Math.abs(slope) > 0.073) return null;
    for (const point of points) {
        const residual = point.offset - first.offset - slope * (point.at - first.at) / 1000;
        if (Math.abs(residual) > point.error + first.error + 0.15 + seconds * 0.000015) return null;
    }
    return {slope, uncertainty: (last.error + first.error) / seconds};
}

async function finishObservation(sample, health) {
    const base = observation;
    if (!base || Date.now() < base.nextAt) return;
    const stop = message => {
        saveObservation(null);
        status("#clock-status", message + " 保留原补偿。", "warning");
    };
    if (!sample) {
        health = await readScreenHealth();
        sample = await measureClock("正在复测时钟偏差");
        logClockReading(sample);
    }
    if (sample.at < base.nextAt) return;
    if (!health || clockHealthKey(health) !== base.healthKey)
        return stop("检测到复位或状态不明，观测已停止。");
    const info = await clockConfig();
    if (!info.supportsStorage || info.period !== base.period || info.stored !== base.stored)
        return stop("观测期间屏内补偿已改变。");
    // Fit drift on a continuous timeline, excluding confirmed quarter-second adjustments on reconnect.
    const points = [...base.points, {...sample, offset: sample.offset - (base.shiftSeconds || 0)}];
    const fit = clockFit(points);
    if (!fit || sample.at - base.at > 7 * DAY_MS) return stop("时间跳变或各段走时不一致，请重新观测。");
    if (points.length < 5) {
        saveObservation({...base, points, nextAt: sample.at + base.step});
        status("#clock-status", "已取得 " + points.length + "/5 个测量点，尚未修改补偿。");
        return;
    }
    const days = fit.slope * 86400;
    displayDailyDrift(days);
    if (base.review) {
        saveObservation(null);
        status("#clock-status", "24 小时复核完成。已保留屏内补偿，如需更新请重新观测。");
        return;
    }
    if (Math.abs(fit.slope) <= fit.uncertainty + 0.5 / info.period)
        return stop("偏差在测量误差或定时器分辨率内，无需写入。");
    const period = Math.round(info.period * (1 + fit.slope));
    if (Math.abs(period - RATE_NOMINAL) > RATE_LIMIT) return stop("超出屏幕的补偿范围。");
    const defer = message => {
        // Keep a rolling window. Refit with a fresh sample instead of replaying a queued write.
        const recent = points.slice(-4);
        saveObservation({...base, at: recent[0].at, points: recent, waiting: true, nextAt: sample.at + base.step});
        status("#clock-status", message + " 继续观测，下次重新计算。", "warning");
    };
    const block = writeBlockReason(health);
    if (block) return defer(block + "，未写入补偿。");
    try {
        await saveClockRate(period, days, base.healthKey);
    } catch (error) {
        if (error instanceof RateDeferred) return defer(error.message);
        throw error;
    }
}

async function saveClockRate(period, days, expectedKey = "") {
    showClockProgress("正在复核电压并写入走时补偿…");
    await clockConfig(RATE_FLAG + period, expectedKey);
    showClockProgress("正在读回并核对走时补偿…");
    const checked = await clockConfig();
    if (checked.period !== period || !checked.stored)
        throw new Error("屏幕尚未确认保存走时补偿。");
    saveObservation(null);
    saveProfile({days});
    if (activeTarget) {
        upsertVaultEntry(activeTarget, {
            period,
            residualDrift: days,
            verifiedHours: 0,
            status: days === null ? "saved" : "observing",
            baseline: null,
        });
    }
    displayDailyDrift(days);
    try {
        const sample = await syncAndReadBack();
        if (days !== null) {
            newObservation(sample, await readScreenHealth(), true);
            if (!observation) {
                status("#clock-status", "补偿已保存，复核所需的设备状态未确认。", "warning");
                return;
            }
        }
    } catch (error) {
        if (error instanceof ClockPrecisionWarning) {
            status("#clock-status", `补偿已写入并读回。${error.message}`, "warning");
            return;
        }
        throw new Error(`补偿已写入并读回。${error.message}`);
    }
    status("#clock-status", days === null ? "已保存手动补偿并重新校时。" :
        "已保存补偿并重新校时。复核期间不会自动覆盖已保存的补偿。");
}

$("#observe-minutes").addEventListener("change", () => {
    const select = $("#observe-minutes");
    const minutes = Number(select.value);
    if (select.disabled || !OBSERVE_OPTIONS.includes(minutes)) return;
    observationMinutes = minutes;
    saveProfile({observationMinutes});
    if (observation && !observation.review) {
        const step = minutes * MINUTE_MS / 4;
        const first = observation.points[0];
        saveObservation({...observation, step, waiting: false, points: [first], nextAt: first.at + step});
    }
    status("#clock-status", `已保存 ${minutes} 分钟观测时长。`);
    buttons();
});

$("#manual-rate-form").addEventListener("submit", event => {
    event.preventDefault();
    if ($("#apply-rate").disabled) return;
    const value = $("#manual-rate").valueAsNumber;
    if (!Number.isFinite(value)) {
        status("#clock-status", "请输入手动补偿数值。", true);
        return;
    }
    const perDay = $("#manual-rate-unit").value === "day";
    const units = perDay ? 86400 : 1000000;
    const limit = RATE_LIMIT * units / RATE_NOMINAL;
    if (Math.abs(value) > limit) {
        status("#clock-status", `超出补偿范围，最大可调 ±${limit} ${perDay ? "秒/天" : "ppm"}。`, true);
        return;
    }
    const period = RATE_NOMINAL + Math.round(value * RATE_NOMINAL / units);
    runClock("#apply-rate", () => saveClockRate(period, null));
});

$("#read-clock").addEventListener("click", () => runClock("#read-clock", async () => {
    if (observation && Date.now() >= observation.nextAt) return finishObservation();
    await readScreenHealth();
    const sample = await measureClock();
    displayOffset(sample);
    status("#clock-status", `测量误差约 ±${Math.ceil(sample.error * 10) / 10} 秒。`);
}));

function formatResidual(offset) {
    const residual = Math.round(offset * 100) / 100;
    return residual === 0 ? "0.00 秒" : `${residual > 0 ? "+" : ""}${residual.toFixed(2)} 秒`;
}

$("#sync-only").addEventListener("click", () => runClock("#sync-only", async () => {
    saveObservation(null);
    await clockStatus();
    if (bridgeRevision >= 5) {
        try { await clockConfig(); }
        catch (error) {
            if (!characteristic || !relayReady) throw error;
            clockInfo = undefined;
        }
    }
    if (clockInfo?.supportsStorage) await readScreenHealth();
    const sample = await syncAndReadBack();
    const tag = Number.isFinite(sample?.offset) ? formatResidual(sample.offset) : "";
    status("#clock-status", sample?.writes === 0 && tag
        ? `已同步时间：实测偏差仅 ${tag}，已在精度内无需重写。已停止本轮观测，屏幕补偿未改动。`
        : tag
        ? `已同步时间并核验（偏差 ${tag}），停止本轮观测，屏幕补偿未改动。`
        : "已同步时间，停止本轮观测，屏幕补偿未改动。");
}));

async function waitForAnyRemaining(remaining) {
    let matched = 0;
    await send(DISCOVER, 0, "", {
        statusOnly: true,
        onDiscover(id) {
            if (matched || !remaining.has(id)) return false;
            matched = id;
            return true;
        },
    });
    return matched;
}

async function syncAllTargets() {
    if (clockBusy || pending || uploading || bridgeBusy || !relayReady || bridgeRevision < 6 ||
        !characteristic || !targets.size || targetState === "checking") return;
    const control = characteristic;
    const ids = [...targets.keys()].sort((a, b) => a - b);
    const remaining = new Set(ids);
    const done = [], failed = [];
    let lastSuccess = 0, lastSample = null, lastConfig = null, lastObservation = null;
    batchStates.clear();
    for (const id of ids) batchStates.set(id, bridgePreemptsDiscover && ids.length > 1 ? "并发守候中" : "等待校时");
    clockBusy = true;
    batchSyncing = true;
    batchDone = 0;
    batchTotal = ids.length;
    batchStepLabel = "";
    queuedPage = undefined;
    renderTargets();
    buttons();
    try {
        while (remaining.size) {
            if (characteristic !== control || !relayReady) break;
            let id = 0;
            let wokenByDiscover = false;
            if (bridgePreemptsDiscover && remaining.size > 1) {
                batchStepLabel = `并发守候 · 剩余 ${remaining.size}/${ids.length} 台`;
                for (const rid of remaining) batchStates.set(rid, "并发守候中");
                renderTargets();
                buttons();
                status("#message", `并发校时中（已完成 ${done.length}/${ids.length} 台）：同时等待剩余 ${remaining.size} 台屏幕唤醒，谁先应答立即先校…`);
                status("#clock-status", `正在并发守候剩余 ${remaining.size} 台屏幕唤醒…`);
                showClockProgress(`等待任意一台未校时屏幕应答（剩余 ${remaining.size} 台）…`, batchDone, ids.length);
                id = await waitForAnyRemaining(remaining);
                if (characteristic !== control || !relayReady) break;
                if (!id) {
                    for (const rid of remaining) {
                        foundTargets.delete(rid);
                        batchDone++;
                        batchStates.set(rid, "未完成");
                        failed.push(`${screenName(rid)}：未收到应答`);
                        show(`并发校时：${screenName(rid)} 在本轮守候内未应答。`, true);
                    }
                    remaining.clear();
                    renderTargets();
                    break;
                }
                remaining.delete(id);
                wokenByDiscover = true;
            } else {
                id = remaining.values().next().value;
                remaining.delete(id);
            }
            if (!targets.has(id)) continue;
            const stepNum = done.length + failed.length + 1;
            clearTarget();
            activeTarget = id;
            targetState = "checking";
            batchStepLabel = `第 ${stepNum}/${ids.length} 台 · ${screenName(id)}`;
            batchStates.set(id, wokenByDiscover ? "已唤醒 · 校时中" : "正在唤醒");
            $("#target-label").textContent = `正在校时 ${screenName(id)} (${stepNum}/${ids.length})`;
            renderTargets();
            buttons();
            status("#message", wokenByDiscover
                ? `并发校时 (${stepNum}/${ids.length})：${screenName(id)} 已唤醒，正在立即抢占校时…`
                : `一键全部屏幕校时 (${stepNum}/${ids.length})：正在唤醒 ${screenName(id)}，收到应答后再取实时电脑时间…`);
            status("#clock-status", wokenByDiscover
                ? `${screenName(id)} 已唤醒，正在校时 (${stepNum}/${ids.length})…`
                : `正在唤醒 ${screenName(id)} (${stepNum}/${ids.length})…`);
            showClockProgress(wokenByDiscover ? "目标屏已唤醒，正在建立单播校时…" : "正在唤醒目标屏，等待首次应答…", batchDone, ids.length);
            try {
                await clockStatus();
                if (characteristic !== control || activeTarget !== id) break;
                targetState = "selected";
                batchStates.set(id, "正在校时");
                renderTargets();
                buttons();
                if (bridgeRevision >= 5) {
                    try { await clockConfig(); }
                    catch (error) {
                        if (characteristic !== control || !relayReady) throw error;
                        clockInfo = undefined;
                    }
                }
                if (characteristic !== control || activeTarget !== id) break;
                if (clockInfo?.supportsStorage) await readScreenHealth();
                const prior = clockInfo?.supportsStorage ? loadProfile().observation : null;
                // Reuse the exact single-screen flow: measure live RTT/offset after waking,
                // arm with a fresh probe, sample Date.now() immediately before BLE dispatch, then verify.
                const sample = await syncAndReadBack(prior);
                if (characteristic !== control || activeTarget !== id) break;
                if (prior?.version === 2 && sample.shiftSeconds !== null) {
                    saveObservation({...prior, shiftSeconds: (prior.shiftSeconds || 0) + sample.shiftSeconds});
                }
                foundTargets.add(id);
                lastSuccess = id;
                lastSample = sample;
                lastConfig = clockInfo;
                lastObservation = observation;
                const tag = formatResidual(sample.offset);
                batchDone = done.length + failed.length + 1;
                batchStates.set(id, `已校时 · ${tag}`);
                done.push(`${screenName(id)} (${tag})`);
                renderTargets();
                show(`一键校时 (${stepNum}/${ids.length})：${screenName(id)} 已按实时时间校时并核验（偏差 ${tag}）。`);
            } catch (error) {
                if (characteristic !== control) break;
                if (targetState === "checking") foundTargets.delete(id);
                const reason = error?.message || "未收到应答";
                batchDone = done.length + failed.length + 1;
                batchStates.set(id, "未完成");
                failed.push(`${screenName(id)}：${reason}`);
                renderTargets();
                show(`一键校时 (${stepNum}/${ids.length})：${screenName(id)} 失败（${reason}）。`, true);
            }
        }
        if (characteristic !== control) return;
        if (lastSuccess) {
            activeTarget = lastSuccess;
            targetState = "selected";
            observation = lastObservation;
            $("#target-label").textContent = `正在控制 ${screenName(lastSuccess)}`;
            const record = targets.get(lastSuccess);
            if (record && lastSample) showTargetStatus(record.page, lastSample.seconds);
            if (lastSample) displayOffset(lastSample);
            if (lastConfig) applyClockConfigDisplay(lastConfig);
        } else {
            clearTarget();
        }
        renderTargets();
        const summary = failed.length
            ? `一键全部屏幕校时结束：${done.length}/${ids.length} 台成功，${failed.length} 台未完成（${failed.join("；")}）。`
            : `一键全部屏幕校时完成：全部 ${done.length}/${ids.length} 台屏幕已按实时时间校时并核验。`;
        status("#message", summary, failed.length > 0 && done.length === 0);
        status("#clock-status", summary, failed.length ? (done.length ? "warning" : true) : false);
    } finally {
        batchSyncing = false;
        batchStepLabel = "";
        batchDone = 0;
        batchTotal = 0;
        clockBusy = false;
        showClockProgress("");
        buttons();
    }
}

$("#sync-all-targets").addEventListener("click", syncAllTargets);

function periodMetrics(period) {
    if (!Number.isInteger(period)) return {ppm: null, secPerDay: null};
    const ratio = period / RATE_NOMINAL - 1;
    return {
        ppm: Math.round(ratio * 1000000),
        secPerDay: Math.round(ratio * 86400 * 10) / 10,
    };
}

function loadVault() {
    calibrationVault.clear();
    try {
        const raw = JSON.parse(localStorage.getItem(VAULT_KEY));
        if (!Array.isArray(raw)) return;
        for (const item of raw) {
            if (!item || !Number.isInteger(item.id) || item.id <= 0 || item.id > 0xffffffff) continue;
            const period = Number.isInteger(item.period) && Math.abs(item.period - RATE_NOMINAL) <= RATE_LIMIT
                ? item.period : null;
            const metrics = periodMetrics(period);
            calibrationVault.set(item.id, {
                id: item.id,
                code: typeof item.code === "string" && item.code ? item.code : "L" + identityHex(item.id).slice(-4).toUpperCase(),
                alias: typeof item.alias === "string" ? item.alias.slice(0, 24) : "",
                period,
                ppm: metrics.ppm,
                secPerDay: metrics.secPerDay,
                residualDrift: Number.isFinite(item.residualDrift) ? item.residualDrift : null,
                verifiedHours: Number.isFinite(item.verifiedHours) ? Math.max(0, item.verifiedHours) : 0,
                status: ["stabilized", "tuning", "observing", "saved", "pending", "readonly", "unconfirmed"].includes(item.status) ? item.status : "saved",
                updatedAt: Number.isFinite(item.updatedAt) ? item.updatedAt : Date.now(),
                baseline: item.baseline && typeof item.baseline === "object" ? item.baseline : null,
                rounds: Number.isInteger(item.rounds) && item.rounds >= 0 ? item.rounds : 0,
            });
        }
    } catch { /* Ignore corrupted local cache. */ }
}

function saveVault() {
    try {
        localStorage.setItem(VAULT_KEY, JSON.stringify([...calibrationVault.values()]));
        storageUnavailable = false;
    } catch { storageUnavailable = true; }
}

function upsertVaultEntry(id, patch = {}) {
    if (!Number.isInteger(id) || id <= 0) return null;
    const prev = calibrationVault.get(id) || {
        id,
        code: screenCode(id),
        alias: "",
        period: null,
        ppm: null,
        secPerDay: null,
        residualDrift: null,
        verifiedHours: 0,
        status: "observing",
        updatedAt: Date.now(),
        baseline: null,
        rounds: 0,
    };
    const next = {...prev, ...patch, id, code: patch.code || prev.code || screenCode(id), updatedAt: Date.now()};
    if (Number.isInteger(next.period) && Math.abs(next.period - RATE_NOMINAL) <= RATE_LIMIT) {
        const metrics = periodMetrics(next.period);
        next.ppm = metrics.ppm;
        next.secPerDay = metrics.secPerDay;
    } else if (next.period === null) {
        next.ppm = null;
        next.secPerDay = null;
    }
    calibrationVault.set(id, next);
    saveVault();
    renderVault();
    renderTargets();
    return next;
}

function restorableVaultIds() {
    return [...calibrationVault.values()]
        .filter(entry => Number.isInteger(entry.period) && Math.abs(entry.period - RATE_NOMINAL) <= RATE_LIMIT &&
            validTarget(entry.id) && (targets.size ? targets.has(entry.id) : true))
        .map(entry => entry.id)
        .sort((a, b) => a - b);
}

function vaultStatusLabel(entry, id = entry?.id) {
    const hours = entry?.verifiedHours ? ` · ${entry.verifiedHours.toFixed(1)}h` : "";
    const note = batchStates.get(id);
    const health = targets.get(id)?.health;
    const single = !batchSyncing && id === activeTarget && observation;
    if (note === "本轮失败" || note === "本轮未应答") return {text: note, cls: "warning"};
    if (note === "已校时（旧版不支持补偿）" || note === "仅校时 · 设置未确认") return {text: "仅校时", cls: ""};
    if (single?.waiting) return {text: "等待写入", cls: "warning"};
    if (single) return {text: lowVoltage(health) ? "低压仅观测" :
        single.review ? "只读复核" : `单屏观测 ${single.points.length}/5`, cls: lowVoltage(health) ? "warning" : ""};
    if (!entry) return {text: "待检测", cls: ""};
    if (entry.status === "stabilized") return {text: `已稳定${hours}`, cls: "stable"};
    if (entry.status === "pending") return {text: !lowVoltage(health) && health?.resumed && !health.boot ?
        "复位待确认" : "等待写入", cls: "warning"};
    if (entry.status === "unconfirmed") return {text: "状态未确认", cls: "warning"};
    if (entry.status === "saved") return {text: "已缓存", cls: ""};
    if (!entry.baseline) return {text: "待建基线", cls: ""};
    if (lowVoltage(health)) return {text: "低压仅观测", cls: "warning"};
    if (entry.status === "readonly") return {text: health?.resumed && !health.boot ? "复位待确认" : "仅观测", cls: "warning"};
    if (entry.status === "tuning") return {text: `调校中${hours}`, cls: "tuning"};
    return {text: `正常观测${hours}`, cls: ""};
}

function displayStamp(at) {
    const d = new Date(at);
    const pad = n => String(n).padStart(2, "0");
    return `${pad(d.getMonth() + 1)}/${pad(d.getDate())} ${pad(d.getHours())}:${pad(d.getMinutes())}`;
}

function nextCheckLabel(id, now = Date.now()) {
    if (!targets.has(id)) return "未登记";
    const singleDue = !batchSyncing && activeTarget === id && observation
        ? Math.max(observation.nextAt, retryObservationAt) : 0;
    const stable = calibrationVault.get(id)?.status === "stabilized";
    if (stable && !singleDue) return "已归档";
    if (autoRoundRunning && !stable) return activeTarget === id && clockBusy ? "本轮处理中" : "本轮结束后安排";
    if (!autoCal.enabled && !singleDue) return "未开启";
    if (!characteristic || !relayReady) return "等待连接";
    const fleetDue = autoCal.enabled && !stable ? autoCal.nextRoundAt : 0;
    const due = singleDue && fleetDue ? Math.min(singleDue, fleetDue) : singleDue || fleetDue;
    if (!due || due <= now) return "等待检测";
    return displayStamp(due);
}

function bindScreenDetail(node, id, field) {
    node.dataset.calId = String(id);
    node.dataset.calField = field;
    paintScreenDetail(node);
}

function paintScreenDetail(node) {
    const id = Number(node.dataset.calId);
    const field = node.dataset.calField;
    const health = targets.get(id)?.health;
    let value, warning = false;
    if (field === "voltage") {
        value = health ? `${voltage(health.supplyMv)} / ${voltage(health.rxMv)}` : "尚未读取";
        warning = lowVoltage(health);
        if (node.dataset.readAt !== String(health?.at || 0)) {
            node.dataset.readAt = String(health?.at || 0);
            node.title = health ? `刷新前 / 接收时 · 上次读取 ${new Date(health.at).toLocaleString()}` : "首次成功读取后显示";
        }
    } else if (field === "state") {
        const badge = vaultStatusLabel(calibrationVault.get(id), id);
        value = badge.text;
        warning = badge.cls === "warning";
        node.classList.toggle("stable", badge.cls === "stable");
        node.classList.toggle("tuning", badge.cls === "tuning");
    } else {
        value = nextCheckLabel(id);
    }
    node.classList.toggle("cal-warning", warning);
    if (node.textContent !== value) node.textContent = value;
}

function updateScreenDetails() {
    // Patch text only. Preserve focus and any partially entered alias.
    document.querySelectorAll("[data-cal-field]").forEach(paintScreenDetail);
}

function renderVault() {
    const body = $("#vault-body");
    const table = $("#vault-table");
    const empty = $("#vault-empty");
    const count = $("#vault-count");
    if (!body || !table || !empty) return;
    const entries = [...calibrationVault.values()].sort((a, b) => a.id - b.id);
    if (count) count.textContent = `${entries.length} 条`;
    if (!entries.length) {
        body.replaceChildren();
        table.hidden = true;
        empty.hidden = false;
        return;
    }
    table.hidden = false;
    empty.hidden = true;
    const frag = document.createDocumentFragment();
    for (const entry of entries) {
        const tr = document.createElement("tr");

        const tdName = document.createElement("td");
        const codeSpan = document.createElement("span");
        codeSpan.className = "vault-id";
        codeSpan.textContent = entry.code || screenCode(entry.id);
        const aliasInput = document.createElement("input");
        aliasInput.type = "text";
        aliasInput.className = "vault-alias";
        aliasInput.placeholder = "添加备注名";
        aliasInput.maxLength = 24;
        aliasInput.value = entry.alias || "";
        aliasInput.dataset.vaultAlias = String(entry.id);
        aliasInput.setAttribute("aria-label", `${codeSpan.textContent} 备注名`);
        tdName.append(codeSpan, aliasInput);

        const tdParam = document.createElement("td");
        tdParam.className = "vault-param";
        if (Number.isInteger(entry.period)) {
            const sign = entry.ppm > 0 ? "+" : "";
            const daySign = entry.secPerDay > 0 ? "+" : "";
            tdParam.textContent = `${entry.period} (${sign}${entry.ppm} ppm)`;
            const sub = document.createElement("span");
            sub.className = "vault-sub";
            sub.textContent = `约 ${daySign}${entry.secPerDay.toFixed(1)} 秒/天`;
            tdParam.append(sub);
        } else {
            tdParam.textContent = "—";
        }

        const tdDrift = document.createElement("td");
        if (Number.isFinite(entry.residualDrift)) {
            const rounded = Math.round(entry.residualDrift * 10) / 10;
            tdDrift.textContent = rounded === 0 ? "0.0 秒/天" :
                `${rounded > 0 ? "快" : "慢"} ${Math.abs(rounded).toFixed(1)} 秒/天`;
        } else {
            tdDrift.textContent = "—";
        }

        const tdVoltage = document.createElement("td");
        tdVoltage.className = "vault-voltage";
        bindScreenDetail(tdVoltage, entry.id, "voltage");
        const tdStatus = document.createElement("td");
        const tag = document.createElement("span");
        tag.className = "vault-tag";
        bindScreenDetail(tag, entry.id, "state");
        const when = document.createElement("span");
        when.className = "vault-sub";
        when.textContent = displayStamp(entry.updatedAt);
        when.title = "档案更新 " + new Date(entry.updatedAt).toLocaleString();
        tdStatus.append(tag, when);
        const tdNext = document.createElement("td");
        tdNext.className = "vault-next";
        bindScreenDetail(tdNext, entry.id, "next");

        const tdActions = document.createElement("td");
        const wrap = document.createElement("div");
        wrap.className = "vault-actions";
        const applyBtn = document.createElement("button");
        applyBtn.type = "button";
        applyBtn.textContent = "写入此屏";
        applyBtn.dataset.vaultApply = String(entry.id);
        const delBtn = document.createElement("button");
        delBtn.type = "button";
        delBtn.textContent = "删除";
        delBtn.dataset.vaultDelete = String(entry.id);
        wrap.append(applyBtn, delBtn);
        tdActions.append(wrap);

        tr.append(tdName, tdVoltage, tdParam, tdDrift, tdStatus, tdNext, tdActions);
        frag.append(tr);
    }
    body.replaceChildren(frag);
}

function loadAutoCal() {
    try {
        const saved = JSON.parse(localStorage.getItem(AUTO_CAL_KEY));
        if (saved && typeof saved === "object") {
            autoCal.enabled = !!saved.enabled;
            if (AUTO_INTERVAL_OPTIONS.includes(Number(saved.intervalMinutes)))
                autoCal.intervalMinutes = Number(saved.intervalMinutes);
            if (AUTO_STABLE_OPTIONS.includes(Number(saved.stableHours)))
                autoCal.stableHours = Number(saved.stableHours);
            autoCal.nextRoundAt = autoCal.enabled ?
                (Number.isFinite(saved.nextRoundAt) && saved.nextRoundAt > 0 ? saved.nextRoundAt : Date.now()) : 0;
            autoCal.roundCount = Number.isInteger(saved.roundCount) && saved.roundCount >= 0 ? saved.roundCount : 0;
            autoCal.lastRunAt = Number.isFinite(saved.lastRunAt) ? saved.lastRunAt : 0;
        }
    } catch { /* Use defaults. */ }
    const intervalEl = $("#auto-interval");
    if (intervalEl) intervalEl.value = String(autoCal.intervalMinutes);
    const stableEl = $("#auto-stable-hours");
    if (stableEl) stableEl.value = String(autoCal.stableHours);
}

function saveAutoCal() {
    try { localStorage.setItem(AUTO_CAL_KEY, JSON.stringify(autoCal)); }
    catch { storageUnavailable = true; }
}

async function syncWakeLock() {
    if (!navigator.wakeLock?.request) return;
    if (autoCal.enabled) {
        if (!wakeLockSentinel) {
            try {
                wakeLockSentinel = await navigator.wakeLock.request("screen");
                wakeLockSentinel.addEventListener?.("release", () => { wakeLockSentinel = null; });
            } catch { /* Wake lock is best-effort. */ }
        }
    } else if (wakeLockSentinel) {
        try { await wakeLockSentinel.release(); } catch { /* Ignore release error. */ }
        wakeLockSentinel = null;
    }
}

function formatDuration(ms) {
    const totalSec = Math.max(0, Math.ceil(ms / 1000));
    const hours = Math.floor(totalSec / 3600);
    const minutes = Math.floor((totalSec % 3600) / 60);
    const seconds = totalSec % 60;
    if (hours) return `${hours} 小时 ${String(minutes).padStart(2, "0")} 分`;
    if (minutes) return `${minutes} 分 ${String(seconds).padStart(2, "0")} 秒`;
    return `${seconds} 秒`;
}

function updateAutoCountdown() {
    if (!pending && !uploading) updateScreenDetails();
    const el = $("#auto-countdown");
    if (!el) return;
    if (!autoCal.enabled) {
        el.hidden = true;
        el.textContent = "";
        return;
    }
    const ids = [...targets.keys()];
    const stableCount = ids.filter(id => calibrationVault.get(id)?.status === "stabilized").length;
    el.hidden = false;
    if (autoRoundRunning) {
        el.textContent = `自动校准正在执行第 ${autoCal.roundCount + 1} 轮 · 已稳定 ${stableCount}/${ids.length} 台`;
        return;
    }
    if (!relayReady || !characteristic) {
        el.textContent = `自动校准已开启（已稳定 ${stableCount}/${ids.length} 台），等待 4.2 寸蓝牙连接后自动恢复…`;
        return;
    }
    const remain = autoCal.nextRoundAt ? Math.max(0, autoCal.nextRoundAt - Date.now()) : 0;
    el.textContent = remain
        ? `自动校准运行中 · 已完成 ${autoCal.roundCount} 轮 · 已稳定 ${stableCount}/${ids.length} 台 · 下次检测：${formatDuration(remain)}后`
        : `自动校准运行中 · 已稳定 ${stableCount}/${ids.length} 台 · 即将开始下一轮检测…`;
}

function evaluateAutoDrift({baseline, sample, config, health, stableHours = autoCal.stableHours}) {
    const currentPeriod = config.period;
    const healthKey = clockHealthKey(health);
    if (!healthKey) return {action: "reset", reason: "未读到有效运行状态"};
    const block = writeBlockReason(health);
    const canCompare = baseline && baseline.period === currentPeriod &&
        baseline.healthKey === healthKey && baseline.zone === sample.zone &&
        sample.at > baseline.at && sample.at - baseline.at <= 7 * DAY_MS &&
        Number.isFinite(baseline.offset) && Number.isFinite(baseline.error);
    if (!canCompare) {
        return {action: "baseline", reason: baseline ? "屏内参数或复位状态变化，重建基线" : "建立首轮观测基线"};
    }
    const dtSeconds = (sample.at - baseline.at) / 1000;
    const elapsedHours = dtSeconds / 3600;
    if (dtSeconds < 1800) {
        return {action: "wait", elapsedHours, reason: "距基线不足 30 分钟，继续累计"};
    }
    const driftSeconds = (sample.offset - baseline.offset) - (baseline.shiftSeconds || 0);
    const slope = driftSeconds / dtSeconds;
    const dailyDrift = slope * 86400;
    const uncertainty = (sample.error + baseline.error) / dtSeconds;
    if (!Number.isFinite(slope) || Math.abs(slope) > 0.073) {
        return {action: "reset", reason: "检测到异常时间跳变，重建基线"};
    }
    const newPeriod = Math.round(currentPeriod * (1 + slope));
    const inRange = Math.abs(newPeriod - RATE_NOMINAL) <= RATE_LIMIT;
    const significant = Math.abs(slope) > uncertainty + 0.5 / currentPeriod && newPeriod !== currentPeriod;
    if (significant) {
        if (!inRange) return {action: "reset", dailyDrift, elapsedHours, reason: "计算出的补偿超出屏幕可调范围"};
        return {action: block ? "defer" : "update", reason: block, newPeriod, dailyDrift, elapsedHours, uncertainty};
    }
    const stable = !(health.resumed && !health.boot) && elapsedHours >= stableHours && uncertainty * 86400 <= 0.6;
    return {action: stable ? "stabilized" : "keep", dailyDrift, elapsedHours, uncertainty};
}

async function runAutoCalibrationRound() {
    if (clockBusy || pending || uploading || bridgeBusy || !relayReady || bridgeRevision < 6 ||
        !characteristic || !targets.size || targetState === "checking") return;
    const control = characteristic;
    const allIds = [...targets.keys()].sort((a, b) => a - b);
    const activeIds = allIds.filter(id => calibrationVault.get(id)?.status !== "stabilized");
    if (!activeIds.length) {
        autoCal.enabled = false;
        autoCal.nextRoundAt = 0;
        saveAutoCal();
        syncWakeLock();
        const msg = `全部 ${allIds.length} 台屏幕均已连续验证稳定，无需继续轮询。`;
        status("#auto-status", msg);
        buttons();
        return;
    }
    const remaining = new Set(activeIds);
    const updated = [], kept = [], stabilized = [], deferred = [], failed = [];
    autoRoundRunning = true;
    let lastSuccess = 0, lastSample = null, lastConfig = null;
    batchStates.clear();
    for (const id of allIds) {
        if (!remaining.has(id)) batchStates.set(id, "已稳定归档");
        else batchStates.set(id, bridgePreemptsDiscover && activeIds.length > 1 ? "并发守候中" : "等待校准");
    }
    clockBusy = true;
    batchSyncing = true;
    batchDone = 0;
    batchTotal = activeIds.length;
    batchStepLabel = "";
    queuedPage = undefined;
    renderTargets();
    buttons();
    status("#auto-status", `正在执行第 ${autoCal.roundCount + 1} 轮自动校准（待核验 ${activeIds.length}/${allIds.length} 台）…`);
    try {
        while (remaining.size) {
            if (characteristic !== control || !relayReady) break;
            let id = 0;
            let wokenByDiscover = false;
            if (bridgePreemptsDiscover && remaining.size > 1) {
                batchStepLabel = `自动校准第 ${autoCal.roundCount + 1} 轮 · 并发守候剩余 ${remaining.size} 台`;
                for (const rid of remaining) batchStates.set(rid, "并发守候中");
                renderTargets();
                buttons();
                status("#message", `自动校准第 ${autoCal.roundCount + 1} 轮：并发守候剩余 ${remaining.size} 台屏幕唤醒…`);
                showClockProgress(`并发守候未稳定屏幕应答（剩余 ${remaining.size} 台）…`, batchDone, activeIds.length);
                id = await waitForAnyRemaining(remaining);
                if (characteristic !== control || !relayReady) break;
                if (!id) {
                    for (const rid of remaining) {
                        foundTargets.delete(rid);
                        batchDone++;
                        batchStates.set(rid, "本轮未应答");
                        failed.push(`${screenName(rid)}：未应答`);
                        show(`自动校准：${screenName(rid)} 本轮未应答，下轮继续。`, true);
                    }
                    remaining.clear();
                    renderTargets();
                    break;
                }
                remaining.delete(id);
                wokenByDiscover = true;
            } else {
                id = remaining.values().next().value;
                remaining.delete(id);
            }
            if (!targets.has(id)) continue;
            const stepNum = batchDone + 1;
            clearTarget();
            activeTarget = id;
            targetState = "checking";
            batchStepLabel = `自动校准 (${stepNum}/${activeIds.length}) · ${screenName(id)}`;
            batchStates.set(id, wokenByDiscover ? "已唤醒 · 检测中" : "正在唤醒");
            $("#target-label").textContent = `正在校准 ${screenName(id)} (${stepNum}/${activeIds.length})`;
            renderTargets();
            buttons();
            showClockProgress(wokenByDiscover ? "已唤醒，正在读取走时与参数…" : "正在唤醒目标屏…", batchDone, activeIds.length);
            try {
                await clockStatus();
                if (characteristic !== control || activeTarget !== id) break;
                targetState = "selected";
                batchStates.set(id, "检测漂移中");
                renderTargets();
                buttons();
                let config;
                try { config = await clockConfig(); }
                catch (error) {
                    if (characteristic !== control || !relayReady) throw error;
                    clockInfo = undefined;
                }
                if (characteristic !== control || activeTarget !== id) break;
                if (!config?.supportsStorage) {
                    const sample = await syncAndReadBack();
                    foundTargets.add(id);
                    lastSuccess = id;
                    lastSample = sample;
                    lastConfig = config;
                    kept.push(screenName(id));
                    batchDone++;
                    batchStates.set(id, config ? "已校时（旧版不支持补偿）" : "仅校时 · 设置未确认");
                    renderTargets();
                    show(`自动校准：${screenName(id)} ${config ? "不支持屏内走时补偿" : "设置未确认"}，已同步时间。`);
                    continue;
                }
                let health = await readScreenHealth();
                const preSample = await measureClock("正在测量累计走时漂移");
                if (characteristic !== control || activeTarget !== id) break;
                const prevEntry = calibrationVault.get(id);
                const decision = evaluateAutoDrift({
                    baseline: prevEntry?.baseline || null,
                    sample: preSample,
                    config,
                    health,
                    stableHours: autoCal.stableHours,
                });
                const healthKey = clockHealthKey(health);
                const nextRounds = (prevEntry?.rounds || 0) + 1;
                let finalPeriod = config.period;
                if (decision.action === "update") {
                    batchStates.set(id, `复核电压 · ${decision.newPeriod}`);
                    renderTargets();
                    showClockProgress("写入前复测电压…", batchDone, activeIds.length);
                    try {
                        await clockConfig(RATE_FLAG + decision.newPeriod, healthKey);
                        const checked = await clockConfig();
                        if (checked.period !== decision.newPeriod || !checked.stored)
                            throw new Error("屏幕未确认保存新走时补偿");
                        finalPeriod = checked.period;
                    } catch (error) {
                        if (!(error instanceof RateDeferred)) throw error;
                        decision.action = "defer";
                        decision.reason = error.message;
                        health = targets.get(id)?.health;
                    }
                }

                // Keep low-voltage samples on the same timeline. Never count a time
                // correction as oscillator drift, or apply a stale proposed period.
                const finalSample = await syncAndReadBack();
                if (characteristic !== control || activeTarget !== id) break;
                const action = decision.action;
                const block = writeBlockReason(health);
                const previous = prevEntry?.baseline;
                const continuous = previous && !["baseline", "reset", "update"].includes(action) &&
                    finalSample.shiftSeconds !== null && clockHealthKey(health) === previous.healthKey;
                const baseline = continuous ? {
                    ...previous,
                    shiftSeconds: (previous.shiftSeconds || 0) + finalSample.shiftSeconds,
                } : clockHealthKey(health) ? {
                    at: finalSample.at, offset: finalSample.offset, error: finalSample.error,
                    period: finalPeriod, healthKey: clockHealthKey(health), zone: finalSample.zone, shiftSeconds: 0,
                } : null;
                const hours = continuous ? Math.round(decision.elapsedHours * 10) / 10 : 0;
                const drift = Number.isFinite(decision.dailyDrift) ? decision.dailyDrift :
                    action === "wait" ? prevEntry?.residualDrift ?? null : null;
                const state = !baseline ? "unconfirmed" :
                    action === "update" ? "tuning" :
                    action === "stabilized" && continuous ? "stabilized" :
                    action === "defer" ? "pending" :
                    block ? "readonly" :
                    continuous && prevEntry?.status === "tuning" ? "tuning" : "observing";
                upsertVaultEntry(id, {
                    period: finalPeriod, residualDrift: drift, verifiedHours: hours,
                    status: state, baseline, rounds: nextRounds,
                });
                const name = screenName(id);
                const measured = drift == null ? "" : `实测漂移 ${drift > 0 ? "+" : ""}${drift.toFixed(1)} 秒/天，`;
                let detail;
                if (state === "tuning" && action === "update") {
                    updated.push(name);
                    batchStates.set(id, `已调校 · ${finalPeriod}`);
                    detail = `已更新补偿至 ${finalPeriod}，开始重新验证`;
                } else if (state === "stabilized") {
                    stabilized.push(name);
                    batchStates.set(id, `已稳定 · ${hours}h`);
                    detail = `连续验证 ${hours} 小时，已归档`;
                } else if (state === "pending") {
                    deferred.push(name);
                    batchStates.set(id, "等待写入");
                    detail = `${block || decision.reason}，保留补偿 ${finalPeriod}，下轮复测后重新计算`;
                } else {
                    kept.push(name);
                    const note = !baseline ? "状态未确认" : block ?
                        (lowVoltage(health) ? "低压仅观测" : "仅观测") : continuous ? `验证中 · ${hours}h` : "已建基线";
                    batchStates.set(id, note);
                    detail = [decision.reason, block, note].filter(Boolean).join("，");
                }
                show(`自动校准：${name} ${measured}${detail}。`);
                foundTargets.add(id);
                lastSuccess = id;
                lastSample = finalSample;
                lastConfig = clockInfo;
                batchDone++;
                renderTargets();
            } catch (error) {
                if (characteristic !== control) break;
                if (targetState === "checking") foundTargets.delete(id);
                const reason = error?.message || "未收到应答";
                batchDone++;
                batchStates.set(id, "本轮失败");
                failed.push(`${screenName(id)}：${reason}`);
                renderTargets();
                show(`自动校准：${screenName(id)} 失败（${reason}）。`, true);
            }
        }
        if (characteristic !== control) return;
        autoCal.roundCount++;
        autoCal.lastRunAt = Date.now();
        if (lastSuccess) {
            activeTarget = lastSuccess;
            targetState = "selected";
            $("#target-label").textContent = `正在控制 ${screenName(lastSuccess)}`;
            const record = targets.get(lastSuccess);
            if (record && lastSample) showTargetStatus(record.page, lastSample.seconds);
            if (lastSample) displayOffset(lastSample);
            if (lastConfig) applyClockConfigDisplay(lastConfig);
        } else {
            clearTarget();
        }
        const stillPending = allIds.filter(id => calibrationVault.get(id)?.status !== "stabilized");
        if (!stillPending.length) {
            autoCal.enabled = false;
            autoCal.nextRoundAt = 0;
            syncWakeLock();
            const doneMsg = `自动校准已完成：全部 ${allIds.length} 台屏幕已连续稳定满 ${autoCal.stableHours} 小时，参数已归档到本机缓存。`;
            status("#auto-status", doneMsg);
            status("#message", doneMsg);
        } else {
            if (autoCal.enabled) {
                autoCal.nextRoundAt = Date.now() + autoCal.intervalMinutes * MINUTE_MS;
            }
            const parts = [];
            if (stabilized.length) parts.push(`新稳定 ${stabilized.length} 台`);
            if (deferred.length) parts.push(`等待写入 ${deferred.length} 台`);
            if (updated.length) parts.push(`更新补偿 ${updated.length} 台`);
            if (kept.length) parts.push(`继续观测 ${kept.length} 台`);
            if (failed.length) parts.push(`本轮未完成 ${failed.length} 台`);
            const summary = `第 ${autoCal.roundCount} 轮检测结束（${parts.join("，") || "无变化"}），剩余 ${stillPending.length}/${allIds.length} 台待稳定。`;
            status("#auto-status", summary, failed.length > 0 && !stabilized.length && !updated.length && !kept.length);
            status("#message", summary);
        }
        saveAutoCal();
        renderTargets();
        renderVault();
    } finally {
        autoRoundRunning = false;
        batchSyncing = false;
        batchStepLabel = "";
        batchDone = 0;
        batchTotal = 0;
        clockBusy = false;
        showClockProgress("");
        buttons();
    }
}

async function restoreVaultTargets(ids) {
    if (clockBusy || pending || uploading || bridgeBusy || !relayReady || bridgeRevision < 6 ||
        !characteristic || !ids.length || targetState === "checking") return;
    const control = characteristic;
    const queue = ids.filter(id => {
        const entry = calibrationVault.get(id);
        return entry && Number.isInteger(entry.period) && Math.abs(entry.period - RATE_NOMINAL) <= RATE_LIMIT;
    });
    if (!queue.length) return;
    const remaining = new Set(queue);
    const done = [], failed = [];
    let lastSuccess = 0, lastSample = null, lastConfig = null;
    batchStates.clear();
    for (const id of queue) batchStates.set(id, bridgePreemptsDiscover && queue.length > 1 ? "并发守候中" : "等待恢复参数");
    clockBusy = true;
    batchSyncing = true;
    batchDone = 0;
    batchTotal = queue.length;
    batchStepLabel = "";
    queuedPage = undefined;
    renderTargets();
    buttons();
    status("#auto-status", `正在向 ${queue.length} 台屏幕写回本地缓存的校时参数…`);
    try {
        while (remaining.size) {
            if (characteristic !== control || !relayReady) break;
            let id = 0;
            let wokenByDiscover = false;
            if (bridgePreemptsDiscover && remaining.size > 1) {
                batchStepLabel = `恢复参数 · 并发守候剩余 ${remaining.size}/${queue.length} 台`;
                for (const rid of remaining) batchStates.set(rid, "并发守候中");
                renderTargets();
                buttons();
                status("#message", `参数恢复中：并发守候剩余 ${remaining.size} 台屏幕唤醒…`);
                showClockProgress(`等待任意一台待恢复屏幕应答（剩余 ${remaining.size} 台）…`, batchDone, queue.length);
                id = await waitForAnyRemaining(remaining);
                if (characteristic !== control || !relayReady) break;
                if (!id) {
                    for (const rid of remaining) {
                        batchDone++;
                        batchStates.set(rid, "未应答");
                        failed.push(`${screenName(rid)}：未收到应答`);
                    }
                    remaining.clear();
                    renderTargets();
                    break;
                }
                remaining.delete(id);
                wokenByDiscover = true;
            } else {
                id = remaining.values().next().value;
                remaining.delete(id);
            }
            const entry = calibrationVault.get(id);
            const stepNum = batchDone + 1;
            clearTarget();
            activeTarget = id;
            targetState = "checking";
            batchStepLabel = `恢复参数 (${stepNum}/${queue.length}) · ${screenName(id)}`;
            batchStates.set(id, wokenByDiscover ? "已唤醒 · 写入参数" : "正在唤醒");
            $("#target-label").textContent = `正在恢复 ${screenName(id)} (${stepNum}/${queue.length})`;
            renderTargets();
            buttons();
            showClockProgress(wokenByDiscover ? `正在写入补偿 ${entry.period}…` : "正在唤醒目标屏…", batchDone, queue.length);
            try {
                await clockStatus();
                if (characteristic !== control || activeTarget !== id) break;
                targetState = "selected";
                batchStates.set(id, `写入 ${entry.period}`);
                renderTargets();
                buttons();
                const current = await clockConfig();
                if (!current.supportsStorage) throw new Error("此屏不支持保存补偿。");
                await clockConfig(RATE_FLAG + entry.period);
                const checked = await clockConfig();
                if (checked.period !== entry.period || !checked.stored)
                    throw new Error("屏幕未确认保存走时补偿");
                const sample = await syncAndReadBack();
                if (characteristic !== control || activeTarget !== id) break;
                const health = await readScreenHealth();
                const healthKey = clockHealthKey(health);
                upsertVaultEntry(id, {
                    period: checked.period,
                    status: healthKey ? "observing" : "unconfirmed",
                    verifiedHours: 0, residualDrift: null,
                    baseline: healthKey ? {
                        at: sample.at,
                        offset: sample.offset,
                        error: sample.error,
                        period: checked.period,
                        healthKey,
                        zone: sample.zone,
                        shiftSeconds: 0,
                    } : null,
                });
                foundTargets.add(id);
                lastSuccess = id;
                lastSample = sample;
                lastConfig = checked;
                batchDone++;
                done.push(`${screenName(id)} (${checked.period})`);
                batchStates.set(id, `已恢复 · ${checked.period}`);
                renderTargets();
                show(`参数恢复 (${stepNum}/${queue.length})：${screenName(id)} 已写回补偿 ${checked.period} 并完成校时。`);
            } catch (error) {
                if (characteristic !== control) break;
                const reason = error?.message || "未收到应答";
                batchDone++;
                batchStates.set(id, "恢复失败");
                failed.push(`${screenName(id)}：${reason}`);
                renderTargets();
                show(`参数恢复 (${stepNum}/${queue.length})：${screenName(id)} 失败（${reason}）。`, true);
            }
        }
        if (characteristic !== control) return;
        if (lastSuccess) {
            activeTarget = lastSuccess;
            targetState = "selected";
            $("#target-label").textContent = `正在控制 ${screenName(lastSuccess)}`;
            const record = targets.get(lastSuccess);
            if (record && lastSample) showTargetStatus(record.page, lastSample.seconds);
            if (lastSample) displayOffset(lastSample);
            if (lastConfig) applyClockConfigDisplay(lastConfig);
        } else {
            clearTarget();
        }
        renderTargets();
        const summary = failed.length
            ? `参数恢复结束：${done.length}/${queue.length} 台成功，${failed.length} 台未完成（${failed.join("；")}）。`
            : `参数恢复完成：全部 ${done.length}/${queue.length} 台屏幕已写回缓存补偿并校时。`;
        status("#auto-status", summary, failed.length > 0 && done.length === 0);
        status("#message", summary, failed.length > 0 && done.length === 0);
    } finally {
        batchSyncing = false;
        batchStepLabel = "";
        batchDone = 0;
        batchTotal = 0;
        clockBusy = false;
        showClockProgress("");
        buttons();
    }
}

$("#auto-interval")?.addEventListener("change", () => {
    const val = Number($("#auto-interval").value);
    if (!AUTO_INTERVAL_OPTIONS.includes(val)) return;
    autoCal.intervalMinutes = val;
    if (autoCal.enabled && !batchSyncing) {
        autoCal.nextRoundAt = Date.now() + val * MINUTE_MS;
    }
    saveAutoCal();
    updateAutoCountdown();
});

$("#auto-stable-hours")?.addEventListener("change", () => {
    const val = Number($("#auto-stable-hours").value);
    if (!AUTO_STABLE_OPTIONS.includes(val)) return;
    autoCal.stableHours = val;
    saveAutoCal();
    updateAutoCountdown();
});

$("#auto-toggle")?.addEventListener("click", () => {
    if (autoCal.enabled) {
        autoCal.enabled = false;
        autoCal.nextRoundAt = 0;
        saveAutoCal();
        syncWakeLock();
        status("#auto-status", "已停止多屏自动轮询校准。已缓存的校时参数仍保留在本机。");
        buttons();
        return;
    }
    autoCal.enabled = true;
    autoCal.nextRoundAt = Date.now();
    saveAutoCal();
    syncWakeLock();
    buttons();
    return runAutoCalibrationRound();
});

$("#auto-run-now")?.addEventListener("click", () => runAutoCalibrationRound());

$("#vault-restore-all")?.addEventListener("click", () => restoreVaultTargets(restorableVaultIds()));

$("#vault-body")?.addEventListener("click", event => {
    const button = event.target.closest("button");
    if (!button || button.disabled) return;
    if (button.dataset.vaultApply) {
        return restoreVaultTargets([Number(button.dataset.vaultApply)]);
    }
    if (button.dataset.vaultDelete) {
        const id = Number(button.dataset.vaultDelete);
        const label = screenName(id);
        calibrationVault.delete(id);
        saveVault();
        renderVault();
        renderTargets();
        buttons();
        status("#auto-status", `已从本机档案移除 ${label}。`);
    }
});

$("#vault-body")?.addEventListener("change", event => {
    const input = event.target.closest("[data-vault-alias]");
    if (!input) return;
    const id = Number(input.dataset.vaultAlias);
    const entry = calibrationVault.get(id);
    if (!entry) return;
    entry.alias = input.value.trim().slice(0, 24);
    entry.updatedAt = Date.now();
    saveVault();
    renderTargets();
});

$("#vault-export")?.addEventListener("click", () => {
    if (!calibrationVault.size) return;
    const payload = {
        version: 1,
        exportedAt: new Date().toISOString(),
        screens: [...calibrationVault.values()].map(({id, code, alias, period, ppm, secPerDay, residualDrift, verifiedHours, status, updatedAt}) =>
            ({id, code, alias, period, ppm, secPerDay, residualDrift, verifiedHours, status, updatedAt})),
    };
    const blob = new Blob([JSON.stringify(payload, null, 2)], {type: "application/json"});
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = `stellar-calibration-vault-${new Date().toISOString().slice(0, 10)}.json`;
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    status("#auto-status", `已导出 ${payload.screens.length} 条屏幕校时参数档案。`);
});

$("#vault-import-btn")?.addEventListener("click", () => $("#vault-import")?.click());

$("#vault-import")?.addEventListener("change", async () => {
    const input = $("#vault-import");
    const file = input?.files?.[0];
    if (!file) return;
    try {
        const parsed = JSON.parse(await file.text());
        const list = Array.isArray(parsed) ? parsed : Array.isArray(parsed?.screens) ? parsed.screens : null;
        if (!list) throw new Error("文件格式无效");
        let imported = 0;
        for (const item of list) {
            if (!item || !Number.isInteger(item.id) || item.id <= 0 || item.id > 0xffffffff) continue;
            const period = Number.isInteger(item.period) && Math.abs(item.period - RATE_NOMINAL) <= RATE_LIMIT
                ? item.period : null;
            upsertVaultEntry(item.id, {
                code: typeof item.code === "string" && item.code ? item.code : "L" + identityHex(item.id).slice(-4).toUpperCase(),
                alias: typeof item.alias === "string" ? item.alias.slice(0, 24) : "",
                period,
                residualDrift: Number.isFinite(item.residualDrift) ? item.residualDrift : null,
                verifiedHours: Number.isFinite(item.verifiedHours) ? Math.max(0, item.verifiedHours) : 0,
                status: ["stabilized", "tuning", "observing", "saved"].includes(item.status) ? item.status : "saved",
                baseline: null,
            });
            imported++;
        }
        buttons();
        status("#auto-status", imported ? `已导入 ${imported} 条屏幕校时参数档案。` : "文件中未找到有效的屏幕参数。", !imported);
    } catch {
        status("#auto-status", "无法解析导入文件，请选择之前导出的 JSON 档案。", true);
    } finally {
        input.value = "";
    }
});

$("#sync-clock").addEventListener("click", () => runClock("#sync-clock", async () => {
    await clockStatus();
    let config = null;
    if (bridgeRevision >= 5) {
        try { config = await clockConfig(); }
        catch (error) {
            if (!characteristic || !relayReady) throw error;
            clockInfo = undefined;
        }
    }
    if (config?.supportsStorage) {
        saveObservation(null);
        return beginObservation();
    }
    const sample = await syncAndReadBack();
    const tag = Number.isFinite(sample?.offset) ? formatResidual(sample.offset) : "";
    status("#clock-status", tag ? `已同步并读回屏幕时间（偏差 ${tag}）。` : "已同步并读回屏幕时间。");
}));

$("#apply-refresh").addEventListener("click", () => runClock("#apply-refresh", async () => {
    const minutes = Number($("#refresh-interval").value);
    await clockStatus();
    const config = await clockConfig(minutes);
    if (config.minutes !== minutes) throw new Error("读回间隔与所选值不一致。");
    saveProfile(config.scheduledRefresh ? {scheduledMinutes: minutes} : {minutes});
    status("#clock-status", config.scheduledRefresh ? `设备已采用「${REFRESH_SCHEDULES.get(minutes)}」。` : "已保存并读回全刷间隔。");
}));

function checkAutoCalibrationDue() {
    if (autoCal.enabled || observation) updateAutoCountdown();
    if (!autoCal.enabled || clockBusy || pending || uploading || bridgeBusy || !relayReady ||
        bridgeRevision < 6 || !characteristic || !targets.size || targetState === "checking") return;
    if (autoCal.nextRoundAt && Date.now() >= autoCal.nextRoundAt) {
        runAutoCalibrationRound();
    }
}

setInterval(() => {
    if (observation) {
        buttons();
        if (Date.now() >= Math.max(observation.nextAt, retryObservationAt))
            runClock(null, finishObservation);
    }
    checkAutoCalibrationDue();
}, 1000);

if (typeof document !== "undefined" && document.addEventListener) {
    document.addEventListener("visibilitychange", () => {
        if (document.visibilityState === "visible") {
            syncWakeLock();
            checkAutoCalibrationDue();
        }
    });
}

function galleryPath(artwork, layout) {
    return `gallery/${artwork.id}-${layout === 6 ? 192 : 296}x128.png`;
}

function updateGallery() {
    const layout = Number($("#image-layout").value);
    $("#gallery").querySelectorAll("img").forEach((image, index) => {
        image.width = layout === 6 ? 192 : 296;
        image.src = galleryPath(GALLERY[index], layout);
    });
}

function packPixels(preview) {
    const {width, height, data} = preview;
    const pixels = new Uint8Array(width * 16).fill(255);
    const bayer = [0, 8, 2, 10, 12, 4, 14, 6, 3, 11, 1, 9, 15, 7, 13, 5];
    for (let y = 0; y < height; y++) {
        const nativeX = height - 1 - y;
        for (let x = 0; x < width; x++) {
            const i = (y * width + x) * 4;
            const gray = data[i] * 0.299 + data[i + 1] * 0.587 + data[i + 2] * 0.114;
            const black = gray < (bayer[(y % 4) * 4 + x % 4] + 0.5) * 16;
            data.fill(black ? 0 : 255, i, i + 3);
            if (black) pixels[x * 16 + (nativeX >> 3)] &= ~(0x80 >> (nativeX & 7));
        }
    }
    return pixels;
}

async function prepareImage() {
    const file = $("#image-file").files[0];
    const artwork = selectedArtwork;
    const layout = Number($("#image-layout").value);
    const revision = ++imagePreparation;
    const canvas = $("#image-preview");
    canvas.hidden = true;
    $("#upload-progress").hidden = true;
    $("#upload-metrics").hidden = true;
    preparedImage = null;
    status("#upload-status", "");
    buttons();
    if (!file && !artwork) return;
    try {
        let source = file;
        if (artwork) {
            const response = await fetch(galleryPath(artwork, layout));
            if (!response.ok) throw new Error("图库图片读取失败。");
            source = await response.blob();
        }
        const image = await createImageBitmap(source);
        if (revision !== imagePreparation) {
            image.close();
            return;
        }
        const width = layout === 6 ? 192 : 296;
        const height = 128;
        canvas.width = width;
        canvas.height = height;
        const ctx = canvas.getContext("2d", {willReadFrequently: true});
        const scale = Math.max(width / image.width, height / image.height);
        ctx.fillStyle = "white";
        ctx.fillRect(0, 0, width, height);
        ctx.drawImage(image, (width - image.width * scale) / 2, (height - image.height * scale) / 2, image.width * scale, image.height * scale);
        image.close();
        const preview = ctx.getImageData(0, 0, width, height);
        const pixels = packPixels(preview);
        ctx.putImageData(preview, 0, 0);
        canvas.hidden = false;
        preparedImage = {layout, pixels};
        status("#upload-status", (artwork ? `「${artwork.title}」 · ` : "") +
            `${width} × ${height} 黑白预览` + (layout === 6 ? " · 右侧日期栏由屏幕生成" : ""));
    } catch {
        if (revision === imagePreparation) status("#upload-status", artwork ? "无法读取这张图库图片，请重试。" :
            "无法读取这张图片。请选 PNG、JPEG 或 WebP。", true);
    }
    buttons();
}

for (const artwork of GALLERY) {
    const button = document.createElement("button");
    button.type = "button";
    button.className = "gallery-item";
    button.dataset.art = artwork.id;
    const image = document.createElement("img");
    image.alt = "";
    image.height = 128;
    const caption = document.createElement("span");
    caption.textContent = artwork.title;
    button.append(image, caption);
    button.addEventListener("click", () => {
        selectedArtwork = artwork;
        $("#image-file").value = "";
        prepareImage();
    });
    $("#gallery").append(button);
}
updateGallery();
$("#image-file").addEventListener("change", () => {
    if (!$("#image-file").files.length && selectedArtwork) return;
    selectedArtwork = undefined;
    prepareImage();
});
$("#image-layout").addEventListener("change", () => {
    updateGallery();
    prepareImage();
});
async function upload({layout, pixels}, target = activeTarget) {
    if (uploading || clockBusy || pending || bridgeBusy || !characteristic ||
        (bridgeRevision >= 6 ? !targets.has(target) : targetState !== "selected") ||
        bridgeRevision < (layout === 9 ? 5 : 3)) return false;
    const control = characteristic;
    const prefix = ((crypto.getRandomValues(new Uint32Array(1))[0] & 0xfffff) || 1) * 4096;
    const progress = $("#upload-progress");
    const metrics = $("#upload-metrics");
    progress.max = pixels.length / 8;
    progress.value = 0;
    progress.hidden = false;
    metrics.textContent = `0% · 0 / ${pixels.length} B · — B/s`;
    metrics.hidden = false;
    uploading = true;
    buttons();
    let started = false;
    try {
        started = await send(IMAGE_START, layout, "等待目标屏准备接收图片…", {token: prefix + 4095, target});
        if (!started) {
            throw new Error("2.9 寸未能开始接收图片。");
        }
        status("#upload-status", "正在发送图片…");
        const transferStart = performance.now();
        for (let index = 0; index < progress.max; index++) {
            const chunk = pixels.subarray(index * 8, (index + 1) * 8);
            if (characteristic !== control || !await send(IMAGE_DATA, 0, "", {token: prefix + index, pixels: chunk, target})) {
                throw new Error("图片传输中断，请重新上传。");
            }
            progress.value = index + 1;
            const acknowledged = (index + 1) * 8;
            const percent = Math.floor(acknowledged * 100 / pixels.length);
            const elapsedSeconds = Math.max(1, performance.now() - transferStart) / 1000;
            const rate = Math.round(acknowledged / elapsedSeconds);
            metrics.textContent = `${percent}% · ${acknowledged} / ${pixels.length} B · ${rate} B/s`;
        }
        if (!await send(IMAGE_END, checksum(pixels, pixels.length), "图片已传完，正在校验。", {token: prefix + 4094, target})) {
            throw new Error("图片提交未确认。");
        }
        return true;
    } catch (error) {
        status("#upload-status", error.message, true);
        if (started && characteristic === control) {
            await send(IMAGE_ABORT, 0, "", {token: prefix + 4093, target});
            status("#upload-status", error.message, true);
        }
        return false;
    } finally {
        uploading = false;
        buttons();
    }
}

$("#upload").addEventListener("click", () => {
    if (!$("#upload").disabled) upload(preparedImage);
});

function dataCard({title, lines}) {
    const text = [title, ...lines];
    if (text.every(line => /^[ -~]{0,33}$/.test(line))) {
        const pixels = new Uint8Array(128);
        const encoder = new TextEncoder();
        text.forEach((line, index) => pixels.set(encoder.encode(line), index * 34));
        return {layout: 9, pixels};
    }
    const canvas = document.createElement("canvas");
    canvas.width = 296;
    canvas.height = 128;
    const context = canvas.getContext("2d", {willReadFrequently: true});
    context.fillStyle = "white";
    context.fillRect(0, 0, 296, 128);
    context.fillStyle = "black";
    context.textBaseline = "middle";
    context.font = "600 22px 'Microsoft YaHei UI', sans-serif";
    context.fillText(title, 14, 23, 268);
    context.fillRect(14, 41, 268, 1);
    context.font = "16px 'Microsoft YaHei UI', sans-serif";
    lines.forEach((line, index) => context.fillText(line, 14, 63 + index * 31, 268));
    return {layout: 3, pixels: packPixels(context.getImageData(0, 0, 296, 128))};
}

async function startLocalApi() {
    if (!["127.0.0.1", "localhost"].includes(location.hostname)) return;
    let key, targeting, apiVersion;
    try {
        const reply = await fetch("/api/local", {cache: "no-store"});
        if (!reply.ok) return;
        ({key, targeting, apiVersion} = await reply.json());
        if (!/^[a-f0-9]{48}$/.test(key)) return;
    } catch { return; }
    const client = crypto.randomUUID();
    const headers = {"Content-Type": "application/json", "Authorization": `Bearer ${key}`};
    const post = async (path, data) => {
        const reply = await fetch(path, {method: "POST", headers, body: JSON.stringify({client, ...data})});
        if (!reply.ok) throw new Error("本机 API 请求失败。");
        return reply.json();
    };
    const copy = $("#copy-api");
    copy.hidden = false;
    copy.addEventListener("click", async () => {
        const body = JSON.stringify({device: apiDevice(), title: "Weather", lines: ["25 C", "Humidity 48%"]});
        await navigator.clipboard.writeText(`Invoke-RestMethod -Method Post -Uri '${location.origin}/api/push' -Headers @{Authorization='Bearer ${key}'} -ContentType 'application/json' -Body '${body}'`);
        status("#api-status", "已复制示例。请保持控制台连接目标屏。");
    });
    let claiming = false, apiJob = false;
    let lastApiStatus;
    setInterval(async () => {
        const modern = apiVersion >= 2;
        const supportsTarget = bridgeRevision < 6 || (bridgeRevision === 6 ? targeting === true : modern);
        const control = characteristic;
        const routes = new Map();
        if (control && bridgeRevision >= 5 && supportsTarget) {
            if (modern && bridgeRevision >= 6) {
                for (const id of targets.keys()) routes.set(apiDevice(id), id);
            } else if (targetState === "selected") {
                routes.set(apiDevice(), activeTarget);
            }
        }
        const apiStatus = routes.size ? `可向 ${routes.size} 台已登记屏幕推送数据。` :
            supportsTarget ? "选用新版 2.9 寸目标屏后即可接收推送。" : "本机 API 服务需更新后才能按编号推送。";
        if (!apiJob && apiStatus !== lastApiStatus) {
            status("#api-status", apiStatus);
            lastApiStatus = apiStatus;
        }
        copy.disabled = !supportsTarget || (bridgeRevision >= 6 && !activeTarget);
        const idle = !pending && !uploading && !clockBusy && !bridgeBusy && targetState !== "checking" && !apiJob;
        if (claiming || !modern && (!routes.size || !idle)) return;
        claiming = true;
        let job;
        try {
            ({job} = await post("/api/claim", modern ? {devices: [...routes.keys()], take: idle} : {device: apiDevice()}));
        } catch (error) {
            status("#api-status", error.message, true);
        } finally {
            claiming = false;
        }
        if (!job) return;
        apiJob = true;
        let ok = false;
        try {
            const target = routes.get(job.device ?? "stellar-l");
            if (characteristic === control && target !== undefined &&
                (target ? targets.has(target) : targetState === "selected" && !activeTarget)) {
                status("#api-status", `正在向 ${target ? screenName(target) : "Stellar-L"} 推送…`);
                ok = await upload(dataCard(job), target);
            }
        } catch (error) {
            status("#api-status", error.message, true);
        } finally {
            try {
                await post("/api/done", {id: job.id, ok});
                status("#api-status", ok ? "目标屏已确认显示这条数据。" : "本次推送没有完成。", !ok);
            } catch (error) {
                status("#api-status", error.message, true);
            }
            apiJob = false;
        }
    }, 1000);
}

try { restoreTargets(localStorage.getItem(LAST_RELAY) || ""); }
catch { storageUnavailable = true; }
loadVault();
loadAutoCal();
renderTargets();
renderVault();
buttons();
if (directoryBridge && isSecureContext && navigator.bluetooth?.getDevices) {
    const saved = directoryBridge.replace(/:fleet$/, "");
    navigator.bluetooth.getDevices().then(devices => {
        const selected = devices.find(entry => (entry.id || entry.name) === saved);
        if (!selected || device || bridgeBusy) return;
        selectBridge(selected);
        status("#bridge-status", "可重新连接上次使用的转发屏。");
        buttons();
    }).catch(() => { /* The device picker is available when saved access is unavailable. */ });
}
startLocalApi();
