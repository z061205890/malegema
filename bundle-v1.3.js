"use strict";
(() => {
  // src/core/types.ts
  var OVERLAP_UNITS = 2;

  // src/core/board.ts
  function overlaps(a, b) {
    return Math.abs(a.x - b.x) < OVERLAP_UNITS && Math.abs(a.y - b.y) < OVERLAP_UNITS;
  }
  function isAvailable(card, alive) {
    for (const other of alive) {
      if (other.id === card.id) continue;
      if (other.layer > card.layer && overlaps(card, other)) return false;
    }
    return true;
  }
  function availableCards(alive) {
    const out = [];
    for (const c of alive) if (isAvailable(c, alive)) out.push(c);
    return out;
  }
  function buildRemovalOrder(cards, rng) {
    const alive = cards.slice();
    const order = [];
    while (alive.length > 0) {
      const free = [];
      for (const c of alive) if (isAvailable(c, alive)) free.push(c);
      if (free.length === 0) return null;
      const chosen = rng.pick(free);
      order.push(chosen);
      const idx = alive.indexOf(chosen);
      alive.splice(idx, 1);
    }
    return order;
  }
  function coverageStats(cards) {
    var _a;
    const layers = cards.reduce((m, c) => Math.max(m, c.layer + 1), 0);
    let covered = 0;
    for (const c of cards) {
      if (!isAvailable(c, cards)) covered++;
    }
    const depth = /* @__PURE__ */ new Map();
    let maxStack = 0;
    for (const c of cards) {
      const key = `${c.x},${c.y}`;
      const v = ((_a = depth.get(key)) != null ? _a : 0) + 1;
      depth.set(key, v);
      if (v > maxStack) maxStack = v;
    }
    return { layers, coveredRatio: cards.length === 0 ? 0 : covered / cards.length, maxStack };
  }

  // src/core/rng.ts
  function hashString(input) {
    let h = 2166136261;
    for (let i = 0; i < input.length; i++) {
      h ^= input.charCodeAt(i);
      h = Math.imul(h, 16777619);
    }
    return h >>> 0;
  }
  function createRng(seed) {
    let a = seed >>> 0;
    const next = () => {
      a = a + 1831565813 >>> 0;
      let t = a;
      t = Math.imul(t ^ t >>> 15, t | 1);
      t ^= t + Math.imul(t ^ t >>> 7, t | 61);
      return ((t ^ t >>> 14) >>> 0) / 4294967296;
    };
    const int = (maxExclusive) => Math.floor(next() * maxExclusive);
    return {
      next,
      int,
      pick(items) {
        if (items.length === 0) throw new Error("pick from empty");
        return items[int(items.length)];
      },
      shuffle(items) {
        for (let i = items.length - 1; i > 0; i--) {
          const j = int(i + 1);
          const tmp = items[i];
          items[i] = items[j];
          items[j] = tmp;
        }
        return items;
      }
    };
  }
  function dateKeyUtc8(date = /* @__PURE__ */ new Date()) {
    const shifted = new Date(date.getTime() + 8 * 3600 * 1e3);
    const y = shifted.getUTCFullYear();
    const m = String(shifted.getUTCMonth() + 1).padStart(2, "0");
    const d = String(shifted.getUTCDate()).padStart(2, "0");
    return `${y}-${m}-${d}`;
  }

  // src/core/engine.ts
  var ALL_ITEMS = ["undo", "stash", "shuffle"];
  var SLOT_CAPACITY = 7;
  function rollInitialItems(rng, total = 5) {
    const items = { undo: 1, stash: 1, shuffle: 1 };
    const kinds = ALL_ITEMS.length;
    let rest = Math.max(0, total - kinds);
    while (rest > 0) {
      items[rng.pick(ALL_ITEMS)] += 1;
      rest--;
    }
    return items;
  }
  var GameEngine = class {
    constructor(level, options = {}) {
      this.slots = [];
      this.stash = [];
      this.items = { undo: 1, stash: 1, shuffle: 1 };
      this.status = "playing";
      this.history = [];
      this.moves = 0;
      this.startedAt = Date.now();
      this.endedAt = null;
      var _a, _b, _c;
      this.level = level;
      this.alive = level.cards.map((c) => ({ ...c }));
      this.slotCapacity = (_a = options.slotCapacity) != null ? _a : SLOT_CAPACITY;
      this.rng = createRng((_b = options.seed) != null ? _b : level.meta.seed);
      if (options.initialItems) {
        for (const id of ALL_ITEMS) {
          const n = Math.floor((_c = options.initialItems[id]) != null ? _c : 0);
          this.items[id] = Math.max(0, n);
        }
      }
      if (options.restore) this.applySnapshot(options.restore);
    }
    /** 从存档恢复：只在状态自洽时应用，否则保持新局 */
    applySnapshot(snap) {
      const ids = new Set(this.level.cards.map((c) => c.id));
      const all = [...snap.alive, ...snap.slots, ...snap.stash];
      const consistent = all.every((c) => ids.has(c.id)) && new Set(all.map((c) => c.id)).size === all.length;
      if (!consistent) return;
      this.alive = snap.alive.map((c) => ({ ...c }));
      this.slots = snap.slots.map((c) => ({ ...c }));
      this.stash = snap.stash.map((c) => ({ ...c }));
      this.items = { ...snap.items };
      this.status = snap.status === "playing" ? "playing" : snap.status;
      this.moves = snap.moves;
      if (this.status !== "playing") this.endedAt = Date.now();
    }
    getState() {
      var _a;
      return {
        alive: this.alive.map((c) => ({ ...c })),
        slots: this.slots.map((c) => ({ ...c })),
        stash: this.stash.map((c) => ({ ...c })),
        items: { ...this.items },
        status: this.status,
        moves: this.moves,
        elapsedMs: ((_a = this.endedAt) != null ? _a : Date.now()) - this.startedAt
      };
    }
    getStatus() {
      return this.status;
    }
    availableIds() {
      return availableCards(this.alive).map((c) => c.id);
    }
    isClickable(id) {
      const card = this.alive.find((c) => c.id === id);
      if (!card || this.status !== "playing") return false;
      return isAvailable(card, this.alive);
    }
    /** 点击一张牌。返回事件列表，渲染层据此播放动画。 */
    pick(id) {
      if (this.status !== "playing") return [];
      const card = this.alive.find((c) => c.id === id);
      if (!card) return [];
      if (!isAvailable(card, this.alive)) return [{ type: "blocked", cardId: id }];
      this.pushHistory();
      this.alive = this.alive.filter((c) => c.id !== id);
      this.slots.push(card);
      this.moves++;
      const events = [{ type: "picked", cardId: id, kind: card.kind }];
      const filled = this.slots.length;
      const same = this.slots.filter((s) => s.kind === card.kind);
      if (same.length === 3) {
        this.slots = this.slots.filter((s) => s.kind !== card.kind);
        events.push({
          type: "matched",
          kind: card.kind,
          rescue: filled >= this.slotCapacity - 1,
          lucky: same.some((s) => s.lucky)
        });
      } else if (this.slots.length >= this.slotCapacity) {
        events.push({ type: "slotFull" });
      }
      events.push(...this.checkEnd());
      return events;
    }
    /** 临时区域里的牌重新点回卡槽 */
    pickFromStash(id) {
      if (this.status !== "playing") return [];
      const card = this.stash.find((c) => c.id === id);
      if (!card) return [];
      this.pushHistory();
      this.stash = this.stash.filter((c) => c.id !== id);
      this.slots.push(card);
      this.moves++;
      const events = [{ type: "picked", cardId: id, kind: card.kind }];
      const filled = this.slots.length;
      const same = this.slots.filter((s) => s.kind === card.kind);
      if (same.length === 3) {
        this.slots = this.slots.filter((s) => s.kind !== card.kind);
        events.push({
          type: "matched",
          kind: card.kind,
          rescue: filled >= this.slotCapacity - 1,
          lucky: same.some((s) => s.lucky)
        });
      } else if (this.slots.length >= this.slotCapacity) {
        events.push({ type: "slotFull" });
      }
      events.push(...this.checkEnd());
      return events;
    }
    /** 道具一：撤回最近一次操作（含该操作触发的三消） */
    useUndo() {
      if (this.status !== "playing") return [{ type: "itemRejected", item: "undo", detail: "\u672C\u5C40\u5DF2\u7ED3\u675F" }];
      if (this.items.undo <= 0) return [{ type: "itemRejected", item: "undo", detail: "\u6B21\u6570\u5DF2\u7528\u5B8C" }];
      const prev = this.history.pop();
      if (!prev) return [{ type: "itemRejected", item: "undo", detail: "\u6CA1\u6709\u53EF\u64A4\u56DE\u7684\u64CD\u4F5C" }];
      this.restore(prev);
      this.items.undo--;
      return [{ type: "itemUsed", item: "undo" }];
    }
    /** 道具二：把最早进入卡槽的三张牌移入临时区域 */
    useStash() {
      if (this.status !== "playing") return [{ type: "itemRejected", item: "stash", detail: "\u672C\u5C40\u5DF2\u7ED3\u675F" }];
      if (this.items.stash <= 0) return [{ type: "itemRejected", item: "stash", detail: "\u6B21\u6570\u5DF2\u7528\u5B8C" }];
      if (this.slots.length === 0) return [{ type: "itemRejected", item: "stash", detail: "\u5361\u69FD\u662F\u7A7A\u7684" }];
      this.pushHistory();
      this.items.stash--;
      const moved = this.slots.splice(0, Math.min(3, this.slots.length));
      this.stash.push(...moved);
      return [{ type: "itemUsed", item: "stash", detail: `\u79FB\u51FA ${moved.length} \u5F20` }];
    }
    /** 道具三：重排剩余牌。必须保持种类与数量不变；无法给出有效布局时不消耗道具。 */
    useShuffle() {
      if (this.status !== "playing") return [{ type: "itemRejected", item: "shuffle", detail: "\u672C\u5C40\u5DF2\u7ED3\u675F" }];
      if (this.items.shuffle <= 0) return [{ type: "itemRejected", item: "shuffle", detail: "\u6B21\u6570\u5DF2\u7528\u5B8C" }];
      if (this.alive.length < 3) return [{ type: "itemRejected", item: "shuffle", detail: "\u5269\u4F59\u724C\u592A\u5C11" }];
      const kinds = this.alive.map((c) => c.kind);
      const shuffled = [...kinds];
      this.rng.shuffle(shuffled);
      let changed = 0;
      for (let i = 0; i < this.alive.length; i++) {
        const target = this.alive[i];
        const nextKind = shuffled[i];
        if (target.kind !== nextKind) changed++;
        target.kind = nextKind;
      }
      const after = this.alive.map((c) => c.kind).sort();
      const beforeSorted = [...kinds].sort();
      if (after.length !== beforeSorted.length || after.some((k, i) => k !== beforeSorted[i])) {
        for (let i = 0; i < this.alive.length; i++) this.alive[i].kind = kinds[i];
        return [{ type: "itemRejected", item: "shuffle", detail: "\u6D17\u724C\u6821\u9A8C\u5931\u8D25\uFF0C\u672A\u6D88\u8017\u9053\u5177" }];
      }
      if (changed === 0) {
        return [{ type: "itemRejected", item: "shuffle", detail: "\u5E03\u5C40\u6CA1\u6709\u53D8\u5316\uFF0C\u672A\u6D88\u8017\u9053\u5177" }];
      }
      this.items.shuffle--;
      return [{ type: "itemUsed", item: "shuffle", detail: `\u91CD\u6392 ${changed} \u5F20` }, { type: "shuffled" }];
    }
    /** 复活：清空卡槽中的牌到临时区域之外（作为一次性机会），由外部广告回调触发 */
    revive() {
      if (this.status !== "lost") return [{ type: "itemRejected", detail: "\u53EA\u5728\u5931\u8D25\u540E\u53EF\u7528" }];
      const moved = this.slots.splice(0, Math.max(0, this.slots.length - 3));
      this.stash.push(...moved);
      this.status = "playing";
      this.endedAt = null;
      return [{ type: "itemUsed", detail: `\u590D\u6D3B\uFF1A\u79FB\u51FA ${moved.length} \u5F20` }];
    }
    checkEnd() {
      if (this.alive.length === 0 && this.slots.length === 0 && this.stash.length === 0) {
        this.status = "won";
        this.endedAt = Date.now();
        return [{ type: "won" }];
      }
      if (this.slots.length >= this.slotCapacity) {
        this.status = "lost";
        this.endedAt = Date.now();
        return [{ type: "lost" }];
      }
      return [];
    }
    pushHistory() {
      this.history.push(this.getState());
      if (this.history.length > 30) this.history.shift();
    }
    restore(snap) {
      this.alive = snap.alive.map((c) => ({ ...c }));
      this.slots = snap.slots.map((c) => ({ ...c }));
      this.stash = snap.stash.map((c) => ({ ...c }));
      this.items = { ...snap.items };
      this.status = snap.status;
      this.moves = snap.moves;
      this.endedAt = snap.status === "playing" ? null : Date.now();
    }
  };

  // src/core/generator.ts
  var KIND_POOL = [
    "carrot",
    "apple",
    "corn",
    "watermelon",
    "grape",
    "banana",
    "pumpkin",
    "tomato",
    "strawberry",
    "peach",
    "blueberry",
    "kiwi",
    "hay",
    "grass",
    "clover",
    "mushroom",
    "daisy",
    "sunflower",
    "horseshoe",
    "bell",
    "saddle",
    "hat",
    "bucket",
    "milk"
  ];
  var DAILY_DEFAULTS = {
    version: 2,
    targetCards: 216,
    maxKinds: 18,
    layers: 10,
    slotCapacity: 7,
    pressureCap: 5
  };
  function layerShape(rng, layer, cols, rows, fill) {
    const out = [];
    const cx = (cols - 1) / 2;
    const cy = (rows - 1) / 2;
    const shape = rng.int(5);
    const rx = Math.max(1, cols / 2);
    const ry = Math.max(1, rows / 2);
    for (let gy = 0; gy < rows; gy++) {
      for (let gx = 0; gx < cols; gx++) {
        const dx = (gx - cx) / rx;
        const dy = (gy - cy) / ry;
        const r = Math.hypot(dx, dy);
        let inside = false;
        switch (shape) {
          case 0:
            inside = true;
            break;
          // 矩形
          case 1:
            inside = Math.abs(dx) + Math.abs(dy) <= 1.05;
            break;
          // 菱形
          case 2:
            inside = Math.abs(dx) < 0.35 || Math.abs(dy) < 0.35;
            break;
          // 十字
          case 3:
            inside = r <= 1.02 && r >= 0.45;
            break;
          // 环
          default:
            inside = r <= 1.02;
            break;
        }
        if (!inside) continue;
        if (r > 0.75 && rng.next() > fill) continue;
        out.push({ layer, x: gx * 2, y: gy * 2 });
      }
    }
    return out;
  }
  function markLucky(cards, rng, ratio = 0.07) {
    if (cards.length === 0) return 0;
    const count = Math.max(1, Math.round(cards.length * ratio));
    const indexes = cards.map((_, i) => i);
    rng.shuffle(indexes);
    for (let i = 0; i < Math.min(count, indexes.length); i++) {
      const card = cards[indexes[i]];
      if (card) card.lucky = true;
    }
    return count;
  }
  function generateLevel(dateKey, options = {}) {
    var _a;
    const opt = { ...DAILY_DEFAULTS, ...options };
    const baseSeed = hashString(`malege${dateKey}|v${opt.version}`);
    for (let attempt = 0; attempt < 40; attempt++) {
      const rng = createRng(baseSeed + attempt * 7919 >>> 0);
      const positions = buildLayout(rng, opt);
      const cards = positions.map((p, i) => ({ id: i, kind: "", layer: p.layer, x: p.x, y: p.y }));
      const order = buildRemovalOrder(cards, rng);
      if (!order) continue;
      const assigned = assignKinds(order, rng, opt.maxKinds, opt.slotCapacity, opt.pressureCap);
      if (assigned) {
        for (const c of cards) c.kind = (_a = assigned.byCard.get(c.id)) != null ? _a : "carrot";
        markLucky(cards, rng);
        const meta = {
          dateKey,
          version: opt.version,
          seed: baseSeed,
          layoutId: `${dateKey}-v${opt.version}`,
          cardCount: cards.length,
          kindCount: new Set(cards.map((c) => c.kind)).size,
          layers: coverageStats(cards).layers,
          solution: order.map((c) => c.id),
          generationAttempts: attempt + 1,
          strategy: "slot-simulated"
        };
        return { meta, cards, kkinds: [...new Set(cards.map((c) => c.kind))] };
      }
    }
    return generateConsecutiveFallback(dateKey, opt);
  }
  function buildLayout(rng, opt) {
    var _a;
    const target = Math.round(opt.targetCards / 3) * 3;
    const layers = Math.max(3, opt.layers);
    const aspect = (_a = opt.aspect) != null ? _a : 0.62;
    const rows = Math.max(4, Math.round(Math.sqrt(target / layers / aspect)));
    const cols = Math.max(4, Math.round(rows * aspect));
    const per = Math.ceil(target / layers);
    if (opt.version === 3) {
      const positions2 = [];
      const shape = [[2, 5], [1, 6], [1, 6], [0, 7], [0, 7], [1, 7], [1, 6], [2, 5]];
      for (let layer = 0; layer < layers; layer++) {
        const cells = [];
        for (let y = 0; y < shape.length; y++) {
          const [left, right] = shape[y];
          for (let x = left; x < right; x++) {
            const taper = Math.abs(x - 3) * 0.9 + Math.abs(y - 3.5) * 0.5;
            cells.push({
              layer,
              x: x * 2 + layer % 2,
              y: y * 2 + (layer % 3 === 1 ? 1 : 0),
              rank: taper + rng.next() * 7
            });
          }
        }
        const count = Math.min(target - positions2.length, Math.ceil((target - positions2.length) / (layers - layer)));
        cells.sort((a, b) => a.rank - b.rank);
        positions2.push(...cells.slice(0, count).map(({ layer: layer2, x, y }) => ({ layer: layer2, x, y })));
      }
      return positions2;
    }
    const positions = [];
    for (let layer = 0; layer < layers; layer++) {
      const jitterX = layer % 2 === 1 ? 1 : 0;
      const jitterY = layer % 3 === 1 ? 1 : 0;
      const fill = 0.55 + rng.next() * 0.4;
      const shape = layerShape(rng, layer, cols, rows, fill).map((p) => ({
        layer,
        x: p.x + jitterX + (opt.version === 1 && rng.next() < 0.15 ? 1 : 0),
        y: p.y + jitterY + (opt.version === 1 && rng.next() < 0.15 ? 1 : 0)
      }));
      positions.push(...shape.slice(0, per));
      if (positions.length >= target) break;
    }
    if (opt.version >= 2) {
      const key = ({ layer, x, y }) => `${layer}:${x}:${y}`;
      const used = new Set(positions.map(key));
      for (let cell = 0; positions.length < target; cell++) {
        const x = cell % cols * 2;
        const y = Math.floor(cell / cols) * 2;
        for (let layer = 0; layer < layers && positions.length < target; layer++) {
          const candidate = { layer, x: x + (layer % 2 === 1 ? 1 : 0), y: y + (layer % 3 === 1 ? 1 : 0) };
          if (used.has(key(candidate))) continue;
          used.add(key(candidate));
          positions.push(candidate);
        }
      }
      return positions.slice(0, target);
    }
    let i = 0;
    while (positions.length < target) {
      const base = positions[i % Math.max(1, positions.length)];
      i++;
      if (!base) break;
      positions.push({ layer: base.layer, x: base.x + 4, y: base.y + (i % 2 === 0 ? 0 : 2) });
      if (i > target * 6) break;
    }
    return positions.slice(0, target);
  }
  function assignKinds(order, rng, maxKinds, slotCapacity, pressureCap) {
    var _a;
    const byCard = /* @__PURE__ */ new Map();
    const open = /* @__PURE__ */ new Map();
    const kindPool = KIND_POOL.slice(0, Math.min(maxKinds, KIND_POOL.length));
    const used = /* @__PURE__ */ new Set();
    let openCards = 0;
    const needOf = () => {
      let need = 0;
      for (const n of open.values()) need += 3 - n;
      return need;
    };
    for (let i = 0; i < order.length; i++) {
      const card = order[i];
      if (!card) return null;
      const remAfter = order.length - i - 1;
      const need = needOf();
      const twos = [...open.entries()].filter(([, n2]) => n2 === 2).map(([k]) => k);
      const ones = [...open.entries()].filter(([, n2]) => n2 === 1).map(([k]) => k);
      const reusable = kindPool.filter((k) => !open.has(k) && used.has(k));
      const brandNew = kindPool.filter((k) => !open.has(k) && !used.has(k));
      const fresh = used.size >= kindPool.length ? reusable : [...brandNew, ...reusable];
      const canComplete = twos.length > 0 && remAfter >= need - 1;
      const cap = Math.min(pressureCap, slotCapacity - 1);
      const canExtend = ones.length > 0 && openCards <= cap - 1 && remAfter >= need - 1;
      const canStart = fresh.length > 0 && openCards <= cap - 2 && remAfter >= need + 1;
      let kind = null;
      const pressure = openCards / cap;
      if (canComplete && (pressure > 0.7 || rng.next() < 0.55)) {
        kind = rng.pick(twos);
      } else if (canStart && (pressure < 0.5 || rng.next() < 0.45)) {
        kind = rng.pick(fresh);
        if (kind) used.add(kind);
      } else if (canExtend) {
        kind = rng.pick(ones);
      } else if (canComplete) {
        kind = rng.pick(twos);
      } else if (canStart) {
        kind = rng.pick(fresh);
        if (kind) used.add(kind);
      } else {
        return null;
      }
      if (!kind) return null;
      byCard.set(card.id, kind);
      const n = ((_a = open.get(kind)) != null ? _a : 0) + 1;
      if (n === 3) {
        open.delete(kind);
        openCards -= 2;
      } else {
        open.set(kind, n);
        openCards += 1;
      }
      if (openCards > cap) return null;
      if (openCards > cap) return null;
    }
    return open.size === 0 ? { byCard } : null;
  }
  function generateConsecutiveFallback(dateKey, opt) {
    var _a, _b, _c;
    const seed = hashString(`malege${dateKey}|v${opt.version}|fallback`);
    const rng = createRng(seed);
    const positions = buildLayout(rng, opt);
    const cards = positions.map((p, i) => ({ id: i, kind: "", layer: p.layer, x: p.x, y: p.y }));
    const order = (_a = buildRemovalOrder(cards, rng)) != null ? _a : cards.slice();
    const byCard = /* @__PURE__ */ new Map();
    const kinds = KIND_POOL.slice(0, opt.maxKinds);
    for (let g = 0; g < order.length; g += 3) {
      const kind = (_b = kinds[Math.floor(g / 3) % kinds.length]) != null ? _b : "carrot";
      for (let j = 0; j < 3 && g + j < order.length; j++) {
        const c = order[g + j];
        if (c) byCard.set(c.id, kind);
      }
    }
    for (const c of cards) c.kind = (_c = byCard.get(c.id)) != null ? _c : "carrot";
    markLucky(cards, rng);
    const meta = {
      dateKey,
      version: opt.version,
      seed,
      layoutId: `${dateKey}-v${opt.version}-fallback`,
      cardCount: cards.length,
      kindCount: kinds.length,
      layers: coverageStats(cards).layers,
      solution: order.map((c) => c.id),
      generationAttempts: 40,
      strategy: "consecutive-triples"
    };
    return { meta, cards, kkinds: kinds.slice() };
  }

  // src/core/save.ts
  var SAVE_VERSION = 1;
  function defaultSave(dateKey) {
    return {
      version: SAVE_VERSION,
      dateKey,
      level1Cleared: false,
      level2BestProgress: 0,
      level2BestMs: null,
      attempts: 0,
      horses: [],
      rewardedClears: [],
      tutorialSeen: false,
      settings: { music: true, sfx: true, haptics: true, reduceMotion: false, volume: 0.8 },
      lastLevel: null,
      session: null
    };
  }
  function migrate(raw, dateKey) {
    var _a, _b;
    const base = defaultSave(dateKey);
    if (!raw || typeof raw !== "object") return base;
    const obj = raw;
    const merged = {
      ...base,
      ...obj,
      version: SAVE_VERSION,
      horses: Array.isArray(obj.horses) ? obj.horses.filter((h) => typeof h === "string") : [],
      rewardedClears: Array.isArray(obj.rewardedClears) ? obj.rewardedClears.filter((c) => typeof c === "string") : [],
      settings: { ...base.settings, ...(_a = obj.settings) != null ? _a : {} }
    };
    if (typeof obj.tutorialSeen !== "boolean") {
      merged.tutorialSeen = ((_b = obj.attempts) != null ? _b : 0) > 0 || !!obj.level1Cleared;
    }
    return obj.version !== SAVE_VERSION ? { ...merged, lastLevel: null } : merged;
  }
  var WebSave = class {
    constructor() {
      this.key = "malege.save.v1";
    }
    load(dateKey) {
      var _a;
      try {
        const raw = (_a = globalThis.localStorage) == null ? void 0 : _a.getItem(this.key);
        return raw ? migrate(JSON.parse(raw), dateKey) : defaultSave(dateKey);
      } catch {
        return defaultSave(dateKey);
      }
    }
    save(data) {
      var _a;
      try {
        (_a = globalThis.localStorage) == null ? void 0 : _a.setItem(this.key, JSON.stringify(data));
      } catch {
      }
    }
  };

  // src/content/copy.ts
  var FAIL_LINES = [
    "\u7B2C\u4E00\u5173\u6559\u4F60\u517B\u9A6C\uFF0C\u7B2C\u4E8C\u5173\u8BA9\u4F60\u53D8\u6210\u725B\u9A6C\u3002",
    "\u9A6C\u90FD\u6CA1\u6025\uFF0C\u4F60\u600E\u4E48\u6025\u4E86\uFF1F",
    "\u672C\u4EE5\u4E3A\u662F\u5343\u91CC\u9A6C\uFF0C\u7ED3\u679C\u662F\u725B\u9A6C\u3002",
    "\u80A5\u80A5\u9A6C\u8868\u793A\u975E\u5E38\u5931\u671B\u3002",
    "\u9A6C\u5931\u524D\u8E44\uFF0C\u518D\u6765\u4E00\u5C40\u3002",
    "\u522B\u6025\uFF0C\u4F60\u7684\u9A6C\u8FD8\u5728\u7B49\u4F60\u3002",
    "\u8349\u539F\u9A6C\u738B\u7684\u4F4D\u7F6E\u8FD8\u7A7A\u7740\u5462\u3002",
    "\u5361\u69FD\u6EE1\u4E86\uFF0C\u8111\u5B50\u4E5F\u6EE1\u4E86\u3002",
    "\u8FD9\u4E00\u5C40\u4E0D\u7B97\uFF0C\u9A6C\u8BF4\u4E86\u4E0D\u7B97\u3002",
    "\u4F60\u4E0D\u662F\u4E0D\u4F1A\u73A9\uFF0C\u4F60\u53EA\u662F\u624B\u5FEB\u8FC7\u8111\u5B50\u3002",
    "\u9A6C\uFF1A\u6211\u5C3D\u529B\u4E86\uFF0C\u4F60\u522B\u5C3D\u529B\u4E86\u3002",
    "\u4E03\u683C\u5361\u69FD\uFF0C\u88C5\u4E0D\u4E0B\u4F60\u7684\u91CE\u5FC3\u3002",
    "\u8FD9\u5339\u9A6C\u4ECA\u5929\u4E0D\u60F3\u8DD1\u3002",
    "\u5DEE\u4E00\u70B9\u70B9\uFF0C\u5C31\u5DEE\u90A3\u4E48\u4E00\u70B9\u70B9\u3002",
    "\u518D\u6765\u4E00\u6B21\uFF0C\u8FD9\u6B21\u522B\u4E71\u70B9\u3002",
    "\u7267\u573A\u7684\u95E8\u6CA1\u5173\uFF0C\u9A6C\u81EA\u5DF1\u8DD1\u4E86\u3002",
    "\u4F60\u7684\u9A6C\u5728\u5077\u5077\u770B\u4F60\u7B11\u8BDD\u3002",
    "\u5931\u8D25\u662F\u6210\u529F\u4E4B\u6BCD\uFF0C\u4F60\u8FD9\u5C40\u662F\u5979\u5976\u5976\u3002",
    "\u724C\u8FD8\u5728\uFF0C\u4EBA\u5FEB\u6CA1\u4E86\u3002",
    "\u8FD9\u6CE2\u554A\uFF0C\u8FD9\u6CE2\u662F\u9A6C\u540E\u70AE\u3002",
    "\u9A6C\u8BF4\uFF1A\u6362\u4E2A\u4EBA\u6765\u3002",
    "\u4F60\u70B9\u7684\u4E0D\u662F\u724C\uFF0C\u662F\u5BC2\u5BDE\u3002",
    "\u8FDB\u5EA6\u4E0D\u9519\uFF0C\u5C31\u662F\u6CA1\u901A\u5173\u3002",
    "\u5DEE\u4E09\u5F20\uFF0C\u5DEE\u4E09\u5F20\u554A\uFF01",
    "\u5361\u69FD\u544A\u6025\u7684\u65F6\u5019\uFF0C\u4F60\u8FD8\u5728\u72B9\u8C6B\u3002",
    "\u725B\u9A6C\u4E0D\u5206\u5BB6\uFF0C\u4F60\u548C\u9A6C\u90FD\u7D2F\u4E86\u3002",
    "\u8FD9\u4E00\u628A\uFF0C\u732E\u7ED9\u6240\u6709\u624B\u6ED1\u7684\u4EBA\u3002",
    "\u522B\u4F4E\u5934\uFF0C\u5361\u69FD\u4F1A\u7B11\u3002",
    "\u9A6C\u5DF2\u7ECF\u8EBA\u4E0B\u4E86\uFF0C\u4F60\u4E5F\u8EBA\u4E00\u4F1A\u513F\u5427\u3002",
    "\u518D\u8BD5\u4E00\u6B21\uFF0C\u9A6C\u8BF4\u5B83\u8FD8\u80FD\u62A2\u6551\u3002",
    "\u4F60\u7684\u9A6C\u6B63\u5728\u91CD\u65B0\u8BC4\u4F30\u4F60\u7684\u5B9E\u529B\u3002",
    "\u8FD9\u5C40\u8F93\u4E86\uFF0C\u4F46\u6C14\u52BF\u6CA1\u8F93\u3002",
    "\u60F3\u8D62\u7684\u8BDD\uFF0C\u5148\u628A\u80FD\u70B9\u7684\u90FD\u70B9\u5F00\u3002",
    "\u9A6C\u672F\u4E0D\u7CBE\uFF0C\u6B63\u5E38\u3002",
    "\u4E09\u5F20\u540C\u6B3E\uFF0C\u4F60\u504F\u8981\u62C6\u5F00\u3002"
  ];
  var WIN_LINES = [
    "\u9A6C\u5230\u6210\u529F\uFF0C\u8FD9\u6B21\u662F\u771F\u7684\u3002",
    "\u8349\u539F\u9A6C\u738B\uFF0C\u8BF4\u7684\u5C31\u662F\u4F60\u3002",
    "\u4E07\u9A6C\u5954\u817E\uFF0C\u8E44\u58F0\u5982\u96F7\u3002",
    "\u8FD9\u4E00\u5C40\uFF0C\u9A6C\u670D\u4E86\u3002",
    "\u7267\u573A\u4ECA\u5929\u5F52\u4F60\u7BA1\u3002",
    "\u4ECA\u5929\u4E5F\u662F\u517B\u9A6C\u9AD8\u624B\uFF01",
    "\u7A33\u7A33\u5F53\u5F53\uFF0C\u4E00\u5339\u597D\u9A6C\u3002",
    "\u9A6C\u573A\u53C8\u6DFB\u4E00\u5458\u731B\u5C06\u3002",
    "\u8E44\u58F0\u4E00\u54CD\uFF0C\u9EC4\u91D1\u4E07\u4E24\u3002",
    "\u6536\u5DE5\uFF0C\u56DE\u7267\u573A\u6570\u9A6C\u3002"
  ];
  var RESCUE_LINES = [
    "\u6781\u9650\u6551\u573A\uFF01",
    "\u5DEE\u4E00\u70B9\u5C31\u7FFB\u8F66\u4E86\uFF01",
    "\u9A6C\u4E0A\u7FFB\u76D8\uFF01",
    "\u6709\u60CA\u65E0\u9669\uFF01",
    "\u6700\u540E\u4E00\u683C\u4E5F\u80FD\u6551\u56DE\u6765\uFF01"
  ];
  function pickWinLine(seed) {
    var _a;
    return (_a = WIN_LINES[Math.abs(Math.floor(seed)) % WIN_LINES.length]) != null ? _a : WIN_LINES[0];
  }
  function pickRescueLine(seed) {
    var _a;
    return (_a = RESCUE_LINES[Math.abs(Math.floor(seed)) % RESCUE_LINES.length]) != null ? _a : RESCUE_LINES[0];
  }
  function pickFailLine(progress, attempts, remaining) {
    var _a;
    const seed = (progress * 7 + attempts * 13 + remaining * 3) % FAIL_LINES.length;
    return (_a = FAIL_LINES[seed]) != null ? _a : FAIL_LINES[0];
  }
  var HORSES = [
    { id: "pony", name: "\u5976\u6CB9\u5C0F\u9A6C", desc: "\u7267\u573A\u65B0\u6765\u7684\uFF0C\u817F\u77ED\u4F46\u5F88\u52AA\u529B\u3002", color: "#F6E2C8", condition: { kind: "level1", value: 1 } },
    { id: "carrot", name: "\u80E1\u841D\u535C\u9A91\u58EB", desc: "\u80E1\u841D\u535C\u5403\u591A\u4E86\uFF0C\u8DD1\u8D77\u6765\u6709\u80A1\u83DC\u5473\u3002", color: "#F08A24", condition: { kind: "bestProgress", value: 20 } },
    { id: "apple", name: "\u82F9\u679C\u8138", desc: "\u8138\u7EA2\u4E0D\u662F\u56E0\u4E3A\u5BB3\u7F9E\uFF0C\u662F\u56E0\u4E3A\u82F9\u679C\u3002", color: "#D94F45", condition: { kind: "bestProgress", value: 30 } },
    { id: "corn", name: "\u7389\u7C73\u65CB\u98CE", desc: "\u9B03\u6BDB\u50CF\u7389\u7C73\u987B\uFF0C\u98CE\u4E00\u5439\u5C31\u4E71\u3002", color: "#F2C14E", condition: { kind: "bestProgress", value: 40 } },
    { id: "berry", name: "\u84DD\u8393\u591C\u884C\u8005", desc: "\u53EA\u5728\u591C\u91CC\u8DD1\uFF0C\u767D\u5929\u7761\u89C9\u3002", color: "#5B6FB5", condition: { kind: "bestProgress", value: 50 } },
    { id: "clover", name: "\u56DB\u53F6\u5E78\u8FD0\u9A6C", desc: "\u636E\u8BF4\u80FD\u5E26\u6765\u597D\u8FD0\uFF0C\u4F46\u53EA\u5E26\u6765\u4E86\u4E00\u70B9\u3002", color: "#4E9E52", condition: { kind: "bestProgress", value: 60 } },
    { id: "bell", name: "\u94C3\u94DB\u4FE1\u4F7F", desc: "\u8DD1\u4E00\u6B65\u54CD\u4E09\u4E0B\uFF0C\u5168\u7267\u573A\u90FD\u77E5\u9053\u5B83\u6765\u4E86\u3002", color: "#E3B23C", condition: { kind: "attempts", value: 5 } },
    { id: "saddle", name: "\u9A6C\u978D\u8001\u624B", desc: "\u9A6C\u978D\u78E8\u5F97\u53D1\u4EAE\uFF0C\u89C1\u8FC7\u5927\u573A\u9762\u3002", color: "#A0522D", condition: { kind: "attempts", value: 10 } },
    { id: "sunflower", name: "\u5411\u65E5\u8475", desc: "\u6C38\u8FDC\u671D\u7740\u592A\u9633\u8DD1\uFF0C\u5076\u5C14\u649E\u6811\u3002", color: "#F2B134", condition: { kind: "attempts", value: 20 } },
    { id: "milk", name: "\u5976\u74F6\u5C0F\u9A6C", desc: "\u8FD8\u5C0F\uFF0C\u8DD1\u4E24\u5708\u5C31\u8981\u559D\u5976\u3002", color: "#F7F3E9", condition: { kind: "bestProgress", value: 75 } },
    { id: "storm", name: "\u4E07\u9A6C\u5954\u817E", desc: "\u901A\u5173\u90A3\u4E00\u523B\u624D\u4F1A\u51FA\u73B0\uFF0C\u8E44\u58F0\u7559\u5F88\u4E45\u3002", color: "#8B5E3C", condition: { kind: "clearLevel2", value: 1 } },
    { id: "king", name: "\u8349\u539F\u9A6C\u738B", desc: "\u4E0D\u662F\u8C01\u90FD\u80FD\u5F53\uFF0C\u5F97\u5148\u8D62\u4E00\u6B21\u3002", color: "#C696AC", condition: { kind: "clearLevel2", value: 1 } }
  ];

  // src/core/collection.ts
  function horseStates(save) {
    return HORSES.map((h) => {
      const c = h.condition;
      let unlocked = false;
      let progressText = "";
      switch (c.kind) {
        case "level1":
          unlocked = save.level1Cleared;
          progressText = save.level1Cleared ? "\u5DF2\u5B8C\u6210" : "\u5B8C\u6210\u7B2C\u4E00\u5173\u89E3\u9501";
          break;
        case "clearLevel2":
          unlocked = save.level2BestMs !== null;
          progressText = unlocked ? "\u5DF2\u901A\u5173" : "\u901A\u5173\u7B2C\u4E8C\u5173\u89E3\u9501";
          break;
        case "bestProgress":
          unlocked = save.level2BestProgress >= c.value;
          progressText = `\u5F53\u65E5\u6700\u4F73 ${Math.min(save.level2BestProgress, c.value)}/${c.value}%`;
          break;
        case "attempts":
          unlocked = save.attempts >= c.value;
          progressText = `\u6311\u6218 ${Math.min(save.attempts, c.value)}/${c.value} \u6B21`;
          break;
      }
      const owned = save.horses.includes(h.id);
      if (owned) {
        unlocked = true;
        progressText = "\u5DF2\u62E5\u6709";
      }
      return { ...h, unlocked, progressText };
    });
  }
  function unlockedCount(save) {
    return horseStates(save).filter((h) => h.unlocked).length;
  }
  function ranchCount(save) {
    return save.horses.length;
  }

  // src/core/rewards.ts
  var MAX_CLEAR_IDS = 200;
  function hash(text3) {
    let h = 2166136261;
    for (let i = 0; i < text3.length; i++) {
      h ^= text3.charCodeAt(i);
      h = Math.imul(h, 16777619);
    }
    return h >>> 0;
  }
  function clearIdFor(dateKey, levelIndex, runId) {
    return `${dateKey}:L${levelIndex}:${runId}`;
  }
  function grantClearReward(save, options) {
    const base = {
      granted: false,
      reason: "not-win",
      horseId: null,
      horseName: null,
      isNewSpecies: false,
      ranchCount: save.horses.length
    };
    if (!options.won) return base;
    if (options.levelIndex !== 2) return { ...base, reason: "tutorial" };
    if (save.rewardedClears.includes(options.clearId)) return { ...base, reason: "duplicate" };
    const horse = HORSES[hash(options.clearId) % HORSES.length];
    const isNewSpecies = !save.horses.includes(horse.id);
    save.horses.push(horse.id);
    save.rewardedClears.push(options.clearId);
    if (save.rewardedClears.length > MAX_CLEAR_IDS) {
      save.rewardedClears.splice(0, save.rewardedClears.length - MAX_CLEAR_IDS);
    }
    return {
      granted: true,
      reason: "granted",
      horseId: horse.id,
      horseName: horse.name,
      isNewSpecies,
      ranchCount: save.horses.length
    };
  }

  // src/app/audio.ts
  var AudioKit = class {
    constructor() {
      this.ctx = null;
      this.master = null;
      this.musicGain = null;
      this.bgmTimer = null;
      this.bgmStep = 0;
      this.voices = 0;
      this.maxVoices = 12;
      this.sfxOn = true;
      this.musicOn = true;
      this.volume = 0.8;
    }
    /** 必须在用户手势里调用一次；重复调用安全。 */
    unlock() {
      var _a;
      if (this.ctx) {
        if (this.ctx.state === "suspended") void this.ctx.resume().catch(() => {
        });
        return;
      }
      const Ctor = (_a = globalThis.AudioContext) != null ? _a : globalThis.webkitAudioContext;
      if (!Ctor) return;
      this.ctx = new Ctor();
      this.master = this.ctx.createGain();
      this.master.gain.value = 0.6 * this.volume;
      this.master.connect(this.ctx.destination);
      this.musicGain = this.ctx.createGain();
      this.musicGain.gain.value = 0.16;
      this.musicGain.connect(this.master);
    }
    setVolume(value) {
      this.volume = Math.min(1, Math.max(0.2, value));
      if (this.master && this.ctx) {
        this.master.gain.setTargetAtTime(0.6 * this.volume, this.ctx.currentTime, 0.02);
      }
    }
    /** 单个音符；超过同时发声上限时直接跳过，避免快速点击爆音。 */
    tone(freq, dur, type, gain = 0.22, when = 0, slideTo) {
      const ctx = this.ctx;
      const master = this.master;
      if (!ctx || !master) return;
      if (this.voices >= this.maxVoices) return;
      const t0 = ctx.currentTime + when;
      const osc = ctx.createOscillator();
      const g = ctx.createGain();
      osc.type = type;
      osc.frequency.setValueAtTime(freq, t0);
      if (slideTo) osc.frequency.exponentialRampToValueAtTime(slideTo, t0 + dur);
      g.gain.setValueAtTime(1e-4, t0);
      g.gain.exponentialRampToValueAtTime(gain, t0 + 0.012);
      g.gain.exponentialRampToValueAtTime(1e-4, t0 + dur);
      osc.connect(g);
      g.connect(master);
      osc.start(t0);
      osc.stop(t0 + dur + 0.02);
      this.voices++;
      globalThis.setTimeout(() => {
        this.voices = Math.max(0, this.voices - 1);
      }, (when + dur) * 1e3 + 40);
    }
    play(name, combo = 1) {
      if (!this.sfxOn || !this.ctx) return;
      switch (name) {
        case "click":
          this.tone(920, 0.05, "sine", 0.12);
          break;
        case "pick":
          this.tone(520, 0.08, "triangle", 0.18, 0, 760);
          this.tone(1040, 0.05, "sine", 0.06, 0.03);
          break;
        case "slot":
          this.tone(300, 0.05, "square", 0.1);
          this.tone(470, 0.09, "triangle", 0.14, 0.02);
          break;
        case "match": {
          const step = Math.min(combo - 1, 5);
          const base = 660 + step * 70;
          [0, 4, 7, 12].forEach((semi, i) => {
            this.tone(base * Math.pow(2, semi / 12), 0.2, "sine", 0.2, i * 0.055);
          });
          this.tone(base * 2, 0.14, "triangle", 0.08, 0.16);
          break;
        }
        case "blocked":
          this.tone(150, 0.08, "square", 0.1);
          this.tone(120, 0.1, "square", 0.08, 0.05);
          break;
        case "item":
          this.tone(420, 0.08, "sawtooth", 0.12);
          this.tone(700, 0.14, "sawtooth", 0.1, 0.05);
          break;
        case "combo":
          this.tone(880, 0.07, "square", 0.1);
          this.tone(1180, 0.09, "square", 0.09, 0.05);
          break;
        case "lucky":
          [1046, 1318, 1568, 2093].forEach((f, i) => this.tone(f, 0.12, "sine", 0.1, i * 0.045));
          break;
        case "danger":
          this.tone(220, 0.12, "triangle", 0.08);
          this.tone(196, 0.16, "triangle", 0.07, 0.14);
          break;
        case "rescue":
          [660, 880, 1100, 1320, 1760].forEach((f, i) => this.tone(f, 0.18, "triangle", 0.16, i * 0.07));
          break;
        case "win":
          [523, 659, 784, 1047].forEach((f, i) => this.tone(f, 0.24, "triangle", 0.22, i * 0.11));
          [1568, 2093].forEach((f, i) => this.tone(f, 0.22, "sine", 0.1, 0.5 + i * 0.12));
          break;
        case "lose":
          [392, 330, 262].forEach((f, i) => this.tone(f, 0.3, "sine", 0.16, i * 0.13));
          break;
        case "reward":
          [784, 988, 1174, 1568].forEach((f, i) => this.tone(f, 0.22, "triangle", 0.18, i * 0.1));
          break;
        case "unlock":
          [1046, 1318, 1568].forEach((f, i) => this.tone(f, 0.26, "sine", 0.12, i * 0.12));
          break;
      }
    }
    /** 欢乐牧场 BGM：C–Am–F–G 循环，木琴旋律 + 拨弦低音 + 轻打击。 */
    startBgm() {
      if (!this.musicOn || this.bgmTimer !== null) return;
      this.unlock();
      const ctx = this.ctx;
      const bus = this.musicGain;
      if (!ctx || !bus) return;
      const chords = [
        [261.63, 329.63, 392],
        // C
        [220, 261.63, 329.63],
        // Am
        [174.61, 220, 261.63],
        // F
        [196, 246.94, 293.66]
        // G
      ];
      const melody = [523.25, 659.25, 783.99, 659.25, 880, 783.99, 659.25, 587.33];
      const stepMs = 300;
      const tick = () => {
        const c = this.ctx;
        const b = this.musicGain;
        if (!c || !b || !this.musicOn) return;
        const now = c.currentTime;
        const step = this.bgmStep;
        const chord = chords[Math.floor(step / 4) % chords.length];
        const f = melody[step % melody.length];
        const pluck = (freq, gain, dur, type, when = 0) => {
          if (this.voices >= this.maxVoices) return;
          const osc = c.createOscillator();
          const g = c.createGain();
          osc.type = type;
          osc.frequency.setValueAtTime(freq, now + when);
          g.gain.setValueAtTime(1e-4, now + when);
          g.gain.exponentialRampToValueAtTime(gain, now + when + 0.02);
          g.gain.exponentialRampToValueAtTime(1e-4, now + when + dur);
          osc.connect(g);
          g.connect(b);
          osc.start(now + when);
          osc.stop(now + when + dur + 0.02);
          this.voices++;
          globalThis.setTimeout(() => {
            this.voices = Math.max(0, this.voices - 1);
          }, (when + dur) * 1e3 + 40);
        };
        pluck(f, 0.2, 0.34, "triangle", 0.01);
        if (step % 2 === 0) pluck(f * 2, 0.06, 0.2, "sine", 0.02);
        if (step % 2 === 0) {
          for (let i = 0; i < chord.length; i++) {
            pluck(chord[i], 0.055, 0.28, "triangle", i * 0.012);
          }
        }
        if (step % 4 === 0) pluck(chord[0] / 2, 0.14, 0.55, "sine", 0.01);
        if (step % 2 === 1) pluck(1200, 0.035, 0.05, "square", 0);
        if (step % 8 === 4) pluck(2400, 0.025, 0.035, "square", 0);
        this.bgmStep++;
      };
      tick();
      this.bgmTimer = globalThis.setInterval(tick, stepMs);
    }
    setBackground(hidden) {
      const ctx = this.ctx;
      if (!ctx) return;
      if (hidden) {
        this.stopBgm();
        if (ctx.state === "running") void ctx.suspend().catch(() => {
        });
      } else {
        void ctx.resume().then(() => this.startBgm()).catch(() => {
        });
      }
    }
    stopBgm() {
      if (this.bgmTimer !== null) {
        globalThis.clearInterval(this.bgmTimer);
        this.bgmTimer = null;
      }
    }
    setMusic(on) {
      this.musicOn = on;
      if (!on) this.stopBgm();
      else this.startBgm();
    }
    setSfx(on) {
      this.sfxOn = on;
    }
  };

  // src/app/theme.ts
  var THEME = {
    sky: "#8FD3F4",
    grass: "#7ECB6B",
    cream: "#FFF7E8",
    brown: "#8B5E3C",
    gold: "#F2B134",
    ink: "#673e22",
    panel: "rgba(255, 243, 214, 0.97)",
    slotBg: "rgba(139, 94, 60, 0.18)",
    danger: "#E4572E",
    success: "#537337"
  };
  var KIND_LABEL = {
    carrot: "\u80E1\u841D\u535C",
    apple: "\u82F9\u679C",
    corn: "\u7389\u7C73",
    watermelon: "\u897F\u74DC",
    grape: "\u8461\u8404",
    banana: "\u9999\u8549",
    pumpkin: "\u5357\u74DC",
    tomato: "\u756A\u8304",
    strawberry: "\u8349\u8393",
    peach: "\u6843\u5B50",
    blueberry: "\u84DD\u8393",
    kiwi: "\u7315\u7334\u6843",
    hay: "\u8349\u6599",
    grass: "\u9752\u8349",
    clover: "\u56DB\u53F6\u8349",
    mushroom: "\u8611\u83C7",
    daisy: "\u96CF\u83CA",
    sunflower: "\u5411\u65E5\u8475",
    horseshoe: "\u9A6C\u8E44\u94C1",
    bell: "\u94C3\u94DB",
    saddle: "\u9A6C\u978D",
    hat: "\u5E3D\u5B50",
    bucket: "\u6C34\u6876",
    milk: "\u725B\u5976"
  };
  function roundRect(ctx, x, y, w, h, r) {
    const rr = Math.min(r, w / 2, h / 2);
    ctx.beginPath();
    ctx.moveTo(x + rr, y);
    ctx.arcTo(x + w, y, x + w, y + h, rr);
    ctx.arcTo(x + w, y + h, x, y + h, rr);
    ctx.arcTo(x, y + h, x, y, rr);
    ctx.arcTo(x, y, x + w, y, rr);
    ctx.closePath();
  }
  function text(ctx, content, x, y, size, color = THEME.ink, align = "center", weight = "700") {
    ctx.save();
    ctx.fillStyle = color;
    ctx.font = `${weight} ${size}px "PingFang SC","Microsoft YaHei",system-ui,sans-serif`;
    ctx.textAlign = align;
    ctx.textBaseline = "middle";
    ctx.fillText(content, x, y);
    ctx.restore();
  }

  // src/app/art.ts
  var TAU = Math.PI * 2;
  function ellipse(ctx, cx, cy, rx, ry, rot = 0) {
    ctx.beginPath();
    ctx.ellipse(cx, cy, rx, ry, rot, 0, TAU);
    ctx.fill();
  }
  function leaf(ctx, cx, cy, r, rot, color) {
    ctx.save();
    ctx.translate(cx, cy);
    ctx.rotate(rot);
    ctx.fillStyle = color;
    ctx.beginPath();
    ctx.ellipse(0, 0, r, r * 0.52, 0, 0, TAU);
    ctx.fill();
    ctx.restore();
  }
  function stem(ctx, x, y, len, color = "#6B4A2F") {
    ctx.save();
    ctx.strokeStyle = color;
    ctx.lineWidth = 0.035;
    ctx.lineCap = "round";
    ctx.beginPath();
    ctx.moveTo(x, y);
    ctx.lineTo(x + 0.01, y - len);
    ctx.stroke();
    ctx.restore();
  }
  function drawKindArt(ctx, kind, size) {
    ctx.save();
    ctx.scale(size, size);
    ctx.translate(0.5, 0.5);
    switch (kind) {
      case "carrot": {
        ctx.fillStyle = "#F08A24";
        ctx.beginPath();
        ctx.moveTo(-0.18, -0.12);
        ctx.lineTo(0.18, -0.12);
        ctx.quadraticCurveTo(0.06, 0.3, 0, 0.42);
        ctx.quadraticCurveTo(-0.06, 0.3, -0.18, -0.12);
        ctx.fill();
        leaf(ctx, -0.1, -0.2, 0.13, -0.7, "#5FA84A");
        leaf(ctx, 0.1, -0.2, 0.13, 0.7, "#4E9E52");
        break;
      }
      case "apple": {
        ctx.fillStyle = "#D94F45";
        ellipse(ctx, -0.1, 0.02, 0.19, 0.22);
        ellipse(ctx, 0.1, 0.02, 0.19, 0.22);
        ctx.fillStyle = "#C63F37";
        ellipse(ctx, 0, 0.06, 0.21, 0.2);
        stem(ctx, 0, -0.2, 0.12);
        leaf(ctx, 0.1, -0.24, 0.1, 0.5, "#4E9E52");
        break;
      }
      case "corn": {
        ctx.fillStyle = "#F2C14E";
        ctx.beginPath();
        ctx.ellipse(0, 0.04, 0.16, 0.3, 0, 0, TAU);
        ctx.fill();
        ctx.fillStyle = "#E0A92E";
        for (let y = -0.2; y < 0.3; y += 0.12) {
          for (let x = -0.08; x <= 0.08; x += 0.08) {
            ellipse(ctx, x, y + (Math.round(x * 100) % 2 ? 0.05 : 0), 0.03, 0.045);
          }
        }
        leaf(ctx, -0.16, 0.16, 0.16, -0.9, "#6DAE4E");
        leaf(ctx, 0.16, 0.16, 0.16, 0.9, "#5FA84A");
        break;
      }
      case "watermelon": {
        ctx.fillStyle = "#4CAF6E";
        ctx.beginPath();
        ctx.arc(0, 0.12, 0.32, Math.PI, TAU);
        ctx.fill();
        ctx.fillStyle = "#E8556D";
        ctx.beginPath();
        ctx.arc(0, 0.12, 0.25, Math.PI, TAU);
        ctx.fill();
        ctx.fillStyle = "#3A2E27";
        for (const [x, y] of [[-0.1, 0], [0.02, -0.04], [0.13, 0.01]]) {
          ellipse(ctx, x, y, 0.018, 0.028);
        }
        break;
      }
      case "grape": {
        const pts = [
          [-0.13, -0.05],
          [0.13, -0.05],
          [0, -0.2],
          [0, 0.1],
          [-0.13, 0.17],
          [0.13, 0.17],
          [0, 0.28]
        ];
        ctx.fillStyle = "#7B5AA6";
        for (const [x, y] of pts) ellipse(ctx, x, y, 0.085, 0.085);
        leaf(ctx, 0.08, -0.32, 0.13, 0.5, "#4E9E52");
        break;
      }
      case "banana": {
        ctx.strokeStyle = "#F5D547";
        ctx.lineWidth = 0.2;
        ctx.lineCap = "round";
        ctx.beginPath();
        ctx.arc(0, -0.06, 0.26, 0.35, Math.PI - 0.35);
        ctx.stroke();
        ctx.strokeStyle = "#E0BE2E";
        ctx.lineWidth = 0.04;
        ctx.beginPath();
        ctx.arc(0, -0.06, 0.26, 0.6, Math.PI - 0.6);
        ctx.stroke();
        break;
      }
      case "pumpkin": {
        ctx.fillStyle = "#E8802A";
        ellipse(ctx, -0.1, 0.04, 0.12, 0.22);
        ellipse(ctx, 0.1, 0.04, 0.12, 0.22);
        ellipse(ctx, 0, 0.04, 0.2, 0.23);
        ctx.fillStyle = "#C96518";
        for (const x of [-0.12, 0, 0.12]) {
          ctx.fillRect(x - 0.012, -0.16, 0.024, 0.4);
        }
        stem(ctx, 0, -0.2, 0.1, "#5C7A3A");
        break;
      }
      case "tomato": {
        ctx.fillStyle = "#E0453C";
        ellipse(ctx, 0, 0.06, 0.25, 0.22);
        ctx.fillStyle = "#4E9E52";
        for (let i = 0; i < 5; i++) {
          const a = i / 5 * TAU - Math.PI / 2;
          leaf(ctx, Math.cos(a) * 0.12, Math.sin(a) * 0.12 - 0.12, 0.085, a, "#4E9E52");
        }
        break;
      }
      case "strawberry": {
        ctx.fillStyle = "#E24B67";
        ctx.beginPath();
        ctx.moveTo(0, 0.34);
        ctx.quadraticCurveTo(-0.26, 0.05, -0.2, -0.08);
        ctx.quadraticCurveTo(0, -0.24, 0.2, -0.08);
        ctx.quadraticCurveTo(0.26, 0.05, 0, 0.34);
        ctx.fill();
        ctx.fillStyle = "#FFF3D6";
        for (const [x, y] of [[-0.1, -0.02], [0.08, 0], [0, 0.12], [-0.04, 0.2], [0.12, 0.1]]) {
          ellipse(ctx, x, y, 0.017, 0.024);
        }
        leaf(ctx, 0, -0.2, 0.13, 0, "#4E9E52");
        break;
      }
      case "peach": {
        ctx.fillStyle = "#F49B8B";
        ellipse(ctx, -0.07, 0.05, 0.2, 0.21);
        ellipse(ctx, 0.07, 0.05, 0.2, 0.21);
        ctx.strokeStyle = "#DB7C6E";
        ctx.lineWidth = 0.02;
        ctx.beginPath();
        ctx.moveTo(0, -0.12);
        ctx.quadraticCurveTo(0.02, 0.1, 0, 0.24);
        ctx.stroke();
        leaf(ctx, 0.12, -0.2, 0.12, 0.45, "#4E9E52");
        break;
      }
      case "blueberry": {
        ctx.fillStyle = "#5B6FB5";
        ellipse(ctx, -0.05, 0.02, 0.19, 0.18);
        ellipse(ctx, 0.13, 0.12, 0.15, 0.14);
        ctx.fillStyle = "#43549A";
        ctx.beginPath();
        ctx.arc(-0.05, -0.02, 0.05, 0, TAU);
        ctx.fill();
        break;
      }
      case "kiwi": {
        ctx.fillStyle = "#8C6B4A";
        ellipse(ctx, 0, 0.02, 0.3, 0.26);
        ctx.fillStyle = "#8DBF4B";
        ellipse(ctx, 0, 0.02, 0.24, 0.2);
        ctx.fillStyle = "#F5F0DC";
        ellipse(ctx, 0, 0.02, 0.06, 0.05);
        ctx.fillStyle = "#3A2E27";
        for (let i = 0; i < 8; i++) {
          const a = i / 8 * TAU;
          ellipse(ctx, Math.cos(a) * 0.13, 0.02 + Math.sin(a) * 0.11, 0.012, 0.02);
        }
        break;
      }
      case "hay": {
        ctx.fillStyle = "#C9A44C";
        ctx.beginPath();
        ctx.moveTo(-0.26, 0.2);
        ctx.lineTo(0.26, 0.06);
        ctx.lineTo(0.26, 0.24);
        ctx.lineTo(-0.26, 0.34);
        ctx.fill();
        ctx.strokeStyle = "#A8832F";
        ctx.lineWidth = 0.02;
        for (const x of [-0.16, 0, 0.16]) {
          ctx.beginPath();
          ctx.moveTo(x, -0.06);
          ctx.lineTo(x + 0.06, 0.3);
          ctx.stroke();
        }
        ctx.fillStyle = "#8B6A2B";
        ctx.fillRect(-0.04, 0.02, 0.08, 0.26);
        break;
      }
      case "grass": {
        ctx.fillStyle = "#6FBF5A";
        for (let i = -2; i <= 2; i++) {
          ctx.beginPath();
          ctx.moveTo(i * 0.1, 0.3);
          ctx.quadraticCurveTo(i * 0.12, -0.02, i * 0.16, -0.28);
          ctx.quadraticCurveTo(i * 0.1, 0, i * 0.06, 0.3);
          ctx.fill();
        }
        break;
      }
      case "clover": {
        ctx.fillStyle = "#4E9E52";
        for (let i = 0; i < 3; i++) {
          const a = i / 3 * TAU - Math.PI / 2;
          ctx.save();
          ctx.translate(Math.cos(a) * 0.13, Math.sin(a) * 0.13 - 0.04);
          ctx.rotate(a);
          ctx.beginPath();
          ctx.ellipse(0, 0, 0.14, 0.1, 0, 0, TAU);
          ctx.fill();
          ctx.restore();
        }
        ctx.strokeStyle = "#3C7C40";
        ctx.lineWidth = 0.035;
        ctx.beginPath();
        ctx.moveTo(0, 0.06);
        ctx.quadraticCurveTo(0.04, 0.2, 0.02, 0.3);
        ctx.stroke();
        break;
      }
      case "mushroom": {
        ctx.fillStyle = "#F3E7D3";
        ctx.fillRect(-0.08, 0.02, 0.16, 0.26);
        ctx.fillStyle = "#C9584B";
        ctx.beginPath();
        ctx.arc(0, 0.02, 0.28, Math.PI, TAU);
        ctx.fill();
        ctx.fillStyle = "#FFF6E9";
        for (const [x, y] of [[-0.14, -0.08], [0.06, -0.14], [0.16, -0.02]]) {
          ellipse(ctx, x, y, 0.045, 0.038);
        }
        break;
      }
      case "daisy": {
        ctx.fillStyle = "#FFFFFF";
        for (let i = 0; i < 8; i++) {
          const a = i / 8 * TAU;
          ctx.save();
          ctx.translate(Math.cos(a) * 0.16, Math.sin(a) * 0.16);
          ctx.rotate(a);
          ctx.beginPath();
          ctx.ellipse(0, 0, 0.14, 0.07, 0, 0, TAU);
          ctx.fill();
          ctx.restore();
        }
        ctx.fillStyle = "#F2B134";
        ellipse(ctx, 0, 0, 0.09, 0.09);
        break;
      }
      case "sunflower": {
        ctx.fillStyle = "#F2B134";
        for (let i = 0; i < 12; i++) {
          const a = i / 12 * TAU;
          ctx.save();
          ctx.translate(Math.cos(a) * 0.22, Math.sin(a) * 0.22);
          ctx.rotate(a);
          ctx.beginPath();
          ctx.ellipse(0, 0, 0.14, 0.06, 0, 0, TAU);
          ctx.fill();
          ctx.restore();
        }
        ctx.fillStyle = "#6B4A2F";
        ellipse(ctx, 0, 0, 0.15, 0.15);
        ctx.fillStyle = "#8A6339";
        ellipse(ctx, -0.05, -0.05, 0.05, 0.05);
        break;
      }
      case "horseshoe": {
        ctx.strokeStyle = "#9AA5B1";
        ctx.lineWidth = 0.14;
        ctx.lineCap = "round";
        ctx.beginPath();
        ctx.arc(0, 0.02, 0.24, Math.PI + 0.5, TAU - 0.5);
        ctx.stroke();
        ctx.fillStyle = "#6E7985";
        for (const [x, y] of [[-0.2, 0.2], [0.2, 0.2], [0, -0.22]]) {
          ellipse(ctx, x, y, 0.028, 0.028);
        }
        break;
      }
      case "bell": {
        ctx.fillStyle = "#E3B23C";
        ctx.beginPath();
        ctx.moveTo(-0.24, 0.18);
        ctx.quadraticCurveTo(-0.18, -0.2, 0, -0.24);
        ctx.quadraticCurveTo(0.18, -0.2, 0.24, 0.18);
        ctx.fill();
        ctx.strokeStyle = "#B98A22";
        ctx.lineWidth = 0.03;
        ctx.beginPath();
        ctx.moveTo(-0.26, 0.2);
        ctx.lineTo(0.26, 0.2);
        ctx.stroke();
        ctx.fillStyle = "#B98A22";
        ellipse(ctx, 0, 0.26, 0.06, 0.05);
        break;
      }
      case "saddle": {
        ctx.fillStyle = "#A0522D";
        ctx.beginPath();
        ctx.moveTo(-0.28, 0.08);
        ctx.quadraticCurveTo(0, -0.18, 0.28, 0.08);
        ctx.quadraticCurveTo(0, 0.22, -0.28, 0.08);
        ctx.fill();
        ctx.fillStyle = "#7A3C20";
        ctx.fillRect(-0.06, 0.06, 0.12, 0.2);
        break;
      }
      case "hat": {
        ctx.fillStyle = "#7A6A5A";
        ellipse(ctx, 0, 0.16, 0.32, 0.1);
        ctx.beginPath();
        ctx.moveTo(-0.2, 0.14);
        ctx.quadraticCurveTo(-0.16, -0.2, 0, -0.2);
        ctx.quadraticCurveTo(0.16, -0.2, 0.2, 0.14);
        ctx.fill();
        ctx.fillStyle = "#5A4C40";
        ctx.fillRect(-0.2, 0.06, 0.4, 0.05);
        break;
      }
      case "bucket": {
        ctx.fillStyle = "#8FA6B8";
        ctx.beginPath();
        ctx.moveTo(-0.22, -0.1);
        ctx.lineTo(0.22, -0.1);
        ctx.lineTo(0.16, 0.26);
        ctx.lineTo(-0.16, 0.26);
        ctx.fill();
        ctx.strokeStyle = "#6E8496";
        ctx.lineWidth = 0.04;
        ctx.beginPath();
        ctx.moveTo(-0.24, -0.1);
        ctx.lineTo(0.24, -0.1);
        ctx.stroke();
        ctx.lineWidth = 0.03;
        ctx.beginPath();
        ctx.arc(0, -0.12, 0.2, Math.PI, TAU);
        ctx.stroke();
        break;
      }
      case "milk": {
        ctx.fillStyle = "#F7F3E9";
        ctx.beginPath();
        ctx.moveTo(-0.12, -0.24);
        ctx.lineTo(0.12, -0.24);
        ctx.lineTo(0.12, -0.08);
        ctx.lineTo(0.18, 0.1);
        ctx.lineTo(0.16, 0.3);
        ctx.lineTo(-0.16, 0.3);
        ctx.lineTo(-0.18, 0.1);
        ctx.lineTo(-0.12, -0.08);
        ctx.fill();
        ctx.strokeStyle = "#D8D0C0";
        ctx.lineWidth = 0.025;
        ctx.stroke();
        ctx.fillStyle = "#8FA6B8";
        ctx.fillRect(-0.14, -0.06, 0.28, 0.06);
        break;
      }
      default: {
        ctx.fillStyle = "#F2B134";
        ellipse(ctx, 0, 0, 0.24, 0.24);
      }
    }
    ctx.restore();
  }

  // src/app/assets.ts
  function loadImage(path) {
    return new Promise((resolve) => {
      try {
        const img = new Image();
        img.decoding = "async";
        img.onload = () => resolve(img);
        img.onerror = () => {
          if (path.endsWith(".webp")) {
            path = path.slice(0, -5) + ".png";
            img.src = path;
          } else resolve(null);
        };
        img.src = path;
      } catch {
        resolve(null);
      }
    });
  }
  var AssetSet = class {
    constructor() {
      this.shades = /* @__PURE__ */ new Map();
      this.cards = /* @__PURE__ */ new Map();
      this.horses = /* @__PURE__ */ new Map();
      this.uiImages = /* @__PURE__ */ new Map();
      this.bgs = /* @__PURE__ */ new Map();
      this.logoImg = null;
      this.manifest = {};
      /** 是否来自用户素材包（决定是否显示 DEV 角标） */
      this.fromUserPack = false;
    }
    async loadManifest(url, onUpdate = () => {
    }) {
      var _a, _b, _c, _d, _e;
      try {
        const injected = globalThis.__MA_ASSETS;
        let data;
        if (injected) {
          data = injected;
        } else {
          const res = await fetch(url);
          if (!res.ok) return false;
          data = await res.json();
        }
        this.manifest = data;
        const cardEntries = Object.entries((_a = data.cards) != null ? _a : {});
        const horseEntries = Object.entries((_b = data.horses) != null ? _b : {});
        if (cardEntries.length > 0 || horseEntries.length > 0) this.fromUserPack = true;
        const load = async (map, name, path) => {
          const img = await loadImage(path);
          if (img) {
            map.set(name, img);
            onUpdate();
          }
        };
        const backgrounds = Object.entries((_c = data.backgrounds) != null ? _c : {});
        const uiEntries = Object.entries((_d = data.ui) != null ? _d : {});
        await Promise.all([
          ...backgrounds.filter(([name]) => name === "home" || name === "game").map(([name, path]) => load(this.bgs, name, path)),
          ...uiEntries.map(([name, path]) => load(this.uiImages, name, path)),
          ...Object.entries((_e = data.shades) != null ? _e : {}).map(([name, path]) => load(this.shades, name, path)),
          ...cardEntries.map(([name, path]) => load(this.cards, name, path)),
          ...data.logo ? [loadImage(data.logo).then((img) => {
            this.logoImg = img;
            onUpdate();
          })] : [],
          ...horseEntries.filter(([name]) => name === "idle").map(([name, path]) => load(this.horses, name, path))
        ]);
        await Promise.all([
          ...backgrounds.filter(([name]) => name !== "home" && name !== "game").map(([name, path]) => load(this.bgs, name, path)),
          ...horseEntries.filter(([name]) => name !== "idle").map(([name, path]) => load(this.horses, name, path))
        ]);
        return true;
      } catch {
        return false;
      }
    }
    has(kind) {
      return this.cards.has(kind);
    }
    shaded(kind) {
      return this.shades.get(kind);
    }
    image(kind) {
      return this.cards.get(kind);
    }
    horse(name) {
      return this.horses.get(name);
    }
    logo() {
      return this.logoImg;
    }
    uiImage(name) {
      return this.uiImages.get(name);
    }
    background(name) {
      return this.bgs.get(name);
    }
    get uiCount() {
      return this.uiImages.size;
    }
    get backgroundCount() {
      return this.bgs.size;
    }
    get cardCount() {
      return this.cards.size;
    }
    get horseCount() {
      return this.horses.size;
    }
  };
  function drawCardFace(ctx, x, y, w, h, kind, dimmed, assets) {
    ctx.save();
    ctx.globalAlpha = dimmed ? 0.52 : 1;
    const img = assets == null ? void 0 : assets.image(kind);
    if (img) {
      ctx.drawImage(img, x, y, w, h);
    } else {
      ctx.fillStyle = "#FFF7E8";
      roundRect(ctx, x, y, w, h, w * 0.16);
      ctx.fill();
      ctx.strokeStyle = dimmed ? "rgba(58,46,39,0.18)" : "rgba(58,46,39,0.32)";
      ctx.lineWidth = Math.max(1.4, w * 0.028);
      ctx.stroke();
      const pad = w * 0.13;
      ctx.save();
      ctx.translate(x + pad, y + pad);
      drawKindArt(ctx, kind, Math.min(w, h) - pad * 2);
      ctx.restore();
      if (!(assets == null ? void 0 : assets.fromUserPack)) {
        text(ctx, "DEV", x + w / 2, y + h * 0.9, w * 0.15, "rgba(58,46,39,0.28)");
      }
    }
    if (dimmed) {
      ctx.strokeStyle = "rgba(58,46,39,0.22)";
      ctx.lineWidth = Math.max(1, w * 0.02);
      roundRect(ctx, x + w * 0.06, y + w * 0.06, w * 0.88, h * 0.88, w * 0.12);
      ctx.stroke();
    }
    ctx.restore();
  }
  function drawHorse(ctx, assets, name, cx, bottomY, maxH) {
    const img = assets == null ? void 0 : assets.horse(name);
    if (!img) return false;
    const scale = Math.min(maxH / img.height, maxH * 1.15 / img.width);
    const w = img.width * scale;
    const h = img.height * scale;
    ctx.drawImage(img, cx - w / 2, bottomY - h, w, h);
    return true;
  }

  // src/app/share.ts
  function drawPoster(ctx, w, h, data, assets) {
    const g = ctx.createLinearGradient(0, 0, 0, h);
    g.addColorStop(0, THEME.sky);
    g.addColorStop(0.55, "#BFE7F5");
    g.addColorStop(0.56, THEME.grass);
    g.addColorStop(1, "#5FAE52");
    ctx.fillStyle = g;
    ctx.fillRect(0, 0, w, h);
    const bg = assets == null ? void 0 : assets.background("home");
    if (bg) {
      const scale = Math.max(w / bg.width, h / bg.height);
      ctx.drawImage(bg, (w - bg.width * scale) / 2, (h - bg.height * scale) / 2, bg.width * scale, bg.height * scale);
    }
    const logo = assets == null ? void 0 : assets.logo();
    if (logo) ctx.drawImage(logo, w * 0.18, h * 0.035, w * 0.64, w * 0.64 * logo.height / logo.width);
    else text(ctx, "\u9A6C\u4E86\u4E2A\u9A6C", w / 2, h * 0.16, 76, THEME.cream);
    const cardX = w * 0.1;
    const cardY = h * 0.3;
    const cardW = w * 0.8;
    const cardH = h * 0.26;
    ctx.save();
    ctx.fillStyle = THEME.panel;
    roundRect(ctx, cardX, cardY, cardW, cardH, 36);
    ctx.fill();
    ctx.restore();
    text(ctx, data.won ? "\u901A\u5173" : "\u8FDB\u5EA6", w / 2, cardY + 66, 30, "rgba(58,46,39,0.6)");
    text(ctx, data.progress + "%", w / 2, cardY + 140, 82, data.won ? THEME.success : THEME.danger);
    text(ctx, "\u7528\u65F6 " + (data.ms / 1e3).toFixed(1) + " \u79D2", w / 2, cardY + 200, 26, "rgba(58,46,39,0.7)");
    text(
      ctx,
      data.dateKey + " \xB7 \u7B2C " + data.attempts + " \u6B21\u6311\u6218",
      w / 2,
      cardY + 244,
      22,
      "rgba(58,46,39,0.55)"
    );
    const kinds = Object.keys(KIND_LABEL).slice(0, 3);
    const size = w * 0.16;
    const gap = w * 0.05;
    const totalW = kinds.length * size + (kinds.length - 1) * gap;
    kinds.forEach((kind, i) => {
      const x = (w - totalW) / 2 + i * (size + gap);
      drawCardFace(ctx, x, h * 0.68, size, size, kind, false, assets);
    });
    text(ctx, data.line, w / 2, h * 0.85, 26, "rgba(58,46,39,0.8)");
    text(ctx, "\u6BCF\u5929\u4E00\u5F20\u65B0\u5730\u56FE \xB7 \u540C\u4E00\u5929\u6240\u6709\u4EBA\u4E00\u6837", w / 2, h * 0.9, 20, "rgba(58,46,39,0.55)");
  }

  // src/app/motion.ts
  function motionProfile(settings) {
    if (settings.reduceMotion) {
      return { decorations: false, flyMs: 90, shakePx: 0, comboToast: false };
    }
    return { decorations: true, flyMs: 190, shakePx: 6, comboToast: true };
  }

  // src/app/background.ts
  var PALETTE = {
    home: { sky: ["#8FD3F4", "#D8F1FA"], hillFar: "#8FCB7E", hillNear: "#6FBF5A", grass: ["#7ECB6B", "#4F9E45"], sun: "#FFE9A8" },
    field: { sky: ["#A7DDF5", "#E7F6FB"], hillFar: "#9BD28A", hillNear: "#79C766", grass: ["#86CF73", "#5EA84F"], sun: "#FFF0BE" },
    win: { sky: ["#FFD79A", "#FFEFD2"], hillFar: "#A8D48F", hillNear: "#7CC366", grass: ["#8BD277", "#5FA84C"], sun: "#FFF3C4" },
    lose: { sky: ["#8FA3C8", "#C9D6EA"], hillFar: "#7FA37A", hillNear: "#5F8A5C", grass: ["#6E9A62", "#4A6E44"], sun: "#E6E9F0" }
  };
  function hills(ctx, w, baseY, amp, color, phase) {
    ctx.beginPath();
    ctx.moveTo(0, baseY + amp);
    for (let x = 0; x <= w; x += 12) {
      const y = baseY - Math.sin(x / w * Math.PI * 2 + phase) * amp;
      ctx.lineTo(x, y);
    }
    ctx.lineTo(w, baseY + amp * 3);
    ctx.lineTo(0, baseY + amp * 3);
    ctx.closePath();
    ctx.fillStyle = color;
    ctx.fill();
  }
  function fence(ctx, w, y, height, color = "#C9A46A") {
    ctx.save();
    ctx.strokeStyle = color;
    ctx.lineWidth = Math.max(3, height * 0.12);
    ctx.lineCap = "round";
    for (let x = w * 0.06; x < w * 0.94; x += w * 0.09) {
      ctx.beginPath();
      ctx.moveTo(x, y);
      ctx.lineTo(x, y - height);
      ctx.stroke();
    }
    for (const offset of [0.25, 0.62]) {
      ctx.beginPath();
      ctx.moveTo(w * 0.04, y - height * offset);
      ctx.lineTo(w * 0.96, y - height * offset);
      ctx.stroke();
    }
    ctx.restore();
  }
  function drawLandscape(ctx, w, h, variant, now) {
    const p = PALETTE[variant];
    const g = ctx.createLinearGradient(0, 0, 0, h);
    g.addColorStop(0, p.sky[0]);
    g.addColorStop(1, p.sky[1]);
    ctx.fillStyle = g;
    ctx.fillRect(0, 0, w, h);
    const sunX = w * 0.82;
    const sunY = h * 0.1;
    const glow = ctx.createRadialGradient(sunX, sunY, 8, sunX, sunY, w * 0.16);
    glow.addColorStop(0, p.sun);
    glow.addColorStop(1, "rgba(255,240,190,0)");
    ctx.fillStyle = glow;
    ctx.beginPath();
    ctx.arc(sunX, sunY, w * 0.16, 0, Math.PI * 2);
    ctx.fill();
    ctx.save();
    ctx.globalAlpha = variant === "field" ? 0.45 : 0.75;
    ctx.fillStyle = "#FFFFFF";
    for (let i = 0; i < 4; i++) {
      const drift = (now / 40 + i * 220) % (w + 240) - 120;
      const cy = h * (0.06 + i * 0.035);
      const r = 26 + i * 6;
      ctx.beginPath();
      ctx.arc(drift, cy, r, 0, Math.PI * 2);
      ctx.arc(drift + r * 0.9, cy + 6, r * 0.75, 0, Math.PI * 2);
      ctx.arc(drift - r * 0.9, cy + 8, r * 0.65, 0, Math.PI * 2);
      ctx.fill();
    }
    ctx.restore();
    hills(ctx, w, h * 0.5, h * 0.035, p.hillFar, 0.6);
    hills(ctx, w, h * 0.56, h * 0.028, p.hillNear, 2.1);
    const grass = ctx.createLinearGradient(0, h * 0.56, 0, h);
    grass.addColorStop(0, p.grass[0]);
    grass.addColorStop(1, p.grass[1]);
    ctx.fillStyle = grass;
    ctx.fillRect(0, h * 0.58, w, h * 0.42);
    if (variant === "win" || variant === "lose") fence(ctx, w, h * 0.6, h * 0.04);
    ctx.save();
    ctx.globalAlpha = 0.35;
    ctx.strokeStyle = "#3E7C36";
    ctx.lineWidth = 2.4;
    for (let i = 0; i < 26; i++) {
      const x = i * 97 % 100 / 100 * w;
      const y = h * (0.64 + i * 37 % 100 / 100 * 0.32);
      ctx.beginPath();
      ctx.moveTo(x, y);
      ctx.quadraticCurveTo(x + 4, y - 10, x + 2, y - 18);
      ctx.moveTo(x, y);
      ctx.quadraticCurveTo(x - 5, y - 8, x - 4, y - 15);
      ctx.stroke();
    }
    ctx.restore();
  }
  function drawLogo(ctx, cx, cy, scale) {
    ctx.save();
    ctx.translate(cx, cy);
    ctx.fillStyle = "rgba(255,247,232,0.94)";
    ctx.beginPath();
    ctx.arc(0, 0, 88 * scale, 0, Math.PI * 2);
    ctx.fill();
    ctx.strokeStyle = THEME.gold;
    ctx.lineWidth = 7 * scale;
    ctx.stroke();
    ctx.save();
    ctx.translate(-4 * scale, 2 * scale);
    ctx.scale(scale, scale);
    ctx.fillStyle = THEME.brown;
    ctx.beginPath();
    ctx.moveTo(-18, 38);
    ctx.quadraticCurveTo(-30, 6, -22, -16);
    ctx.quadraticCurveTo(-17, -33, -6, -39);
    ctx.lineTo(-3, -54);
    ctx.lineTo(5, -40);
    ctx.quadraticCurveTo(20, -31, 31, -16);
    ctx.quadraticCurveTo(39, -7, 34, 4);
    ctx.quadraticCurveTo(29, 14, 15, 12);
    ctx.quadraticCurveTo(7, 26, 7, 38);
    ctx.closePath();
    ctx.fill();
    ctx.fillStyle = "#6B4A2F";
    ctx.beginPath();
    ctx.moveTo(-22, -16);
    ctx.quadraticCurveTo(-36, -6, -30, 16);
    ctx.quadraticCurveTo(-22, 2, -22, -16);
    ctx.fill();
    ctx.fillStyle = "#2C2118";
    ctx.beginPath();
    ctx.arc(27, 0, 2.6, 0, Math.PI * 2);
    ctx.fill();
    ctx.beginPath();
    ctx.arc(14, -22, 3.2, 0, Math.PI * 2);
    ctx.fill();
    ctx.restore();
    ctx.restore();
    const titleY = cy + 132 * scale;
    ctx.save();
    ctx.font = `800 ${84 * scale}px "PingFang SC","Microsoft YaHei",system-ui,sans-serif`;
    ctx.textAlign = "center";
    ctx.textBaseline = "middle";
    ctx.lineJoin = "round";
    ctx.shadowColor = "rgba(58,46,39,0.35)";
    ctx.shadowBlur = 16 * scale;
    ctx.shadowOffsetY = 6 * scale;
    ctx.lineWidth = 12 * scale;
    ctx.strokeStyle = "#5A3B12";
    ctx.strokeText("\u9A6C\u4E86\u4E2A\u9A6C", cx, titleY);
    ctx.shadowColor = "transparent";
    ctx.fillStyle = "#FFF7E8";
    ctx.fillText("\u9A6C\u4E86\u4E2A\u9A6C", cx, titleY);
    ctx.restore();
  }

  // src/app/app.ts
  var W = 750;
  var H = 1334;
  var QUALITY = ["auto", "smooth", "high", "power"];
  var QUALITY_LABEL = { auto: "\u81EA\u9002\u5E94", smooth: "\u6D41\u7545", high: "\u9AD8\u6E05", power: "\u7701\u7535" };
  function makeLevel1(dateKey) {
    const kinds = ["carrot", "apple", "corn"];
    const cards = [];
    let id = 0;
    for (let k = 0; k < kinds.length; k++) {
      for (let n = 0; n < 3; n++) {
        cards.push({ id: id++, kind: kinds[k], layer: 0, x: n * 4 + 4, y: k * 4 + 4, lucky: k === 0 && n === 0 });
      }
    }
    return {
      meta: {
        dateKey,
        version: 1,
        seed: 1,
        layoutId: `${dateKey}-tutorial`,
        cardCount: cards.length,
        kindCount: kinds.length,
        layers: 1,
        solution: cards.map((c) => c.id),
        generationAttempts: 1,
        strategy: "consecutive-triples"
      },
      cards,
      kkinds: kinds
    };
  }
  var MaApp = class {
    constructor(canvas) {
      this.canvas = canvas;
      this.save = new WebSave();
      this.screen = "home";
      this.engine = null;
      this.levelIndex = 1;
      this.flying = [];
      this.shakes = [];
      this.toast = null;
      this.combo = 0;
      this.buttons = [];
      this.board = { x: 0, y: 0, cardW: 64, minX: 0, minY: 0 };
      this.startedAt = 0;
      this.itemBounce = null;
      this.settingsFromGame = false;
      this.raf = 0;
      this.toastTimer = 0;
      this.nextFrame = 0;
      this.lastFrame = 0;
      this.idleTimer = 0;
      this.monitorStart = 0;
      this.monitorFrames = 0;
      this.slowFrames = 0;
      this.fastFrames = 0;
      this.adaptiveTier = 0;
      this.quality = "auto";
      this.showFps = false;
      this.hud = document.getElementById("perf-hud");
      this.animatedScreen = null;
      this.sceneMotionUntil = 0;
      this.boardState = null;
      this.boardLayer = null;
      this.paused = false;
      this.debugGridMode = false;
      this.audio = new AudioKit();
      this.assets = new AssetSet();
      this.particles = [];
      this.lastResult = null;
      this.runId = "";
      this.runFinished = false;
      this.score = 0;
      this.bestCombo = 0;
      this.comboUntil = 0;
      this.dangerArmed = false;
      this.helpPage = 0;
      this.helpMode = "manual";
      this.booted = false;
      this.onVisibility = () => {
        this.audio.setBackground(document.hidden);
        if (document.hidden) {
          cancelAnimationFrame(this.raf);
          clearTimeout(this.toastTimer);
          clearTimeout(this.idleTimer);
          this.raf = this.toastTimer = this.idleTimer = 0;
          this.lastFrame = this.nextFrame = 0;
        } else {
          this.invalidate();
        }
      };
      this.loop = (frame) => {
        var _a, _b, _c, _d, _e, _f, _g;
        this.raf = 0;
        if (document.hidden) return;
        if (frame + 1 < this.nextFrame) {
          this.invalidate();
          return;
        }
        const now = Date.now();
        if (this.animatedScreen !== this.screen) {
          this.animatedScreen = this.screen;
          this.sceneMotionUntil = now + 1600;
        }
        const limit = this.frameLimit();
        const interval = 1e3 / limit;
        this.nextFrame = this.nextFrame > frame - interval * 2 ? Math.max(frame - 1, this.nextFrame) + interval : frame + interval;
        const t = performance.now();
        this.render(now);
        const cost = performance.now() - t;
        const gap = this.lastFrame ? frame - this.lastFrame : 0;
        this.lastFrame = frame;
        if (this.quality === "auto" && gap > 0 && gap < 140) {
          const slow = cost > 14 || limit === 60 && gap > 24;
          this.slowFrames = slow ? this.slowFrames + 1 : Math.max(0, this.slowFrames - 1);
          this.fastFrames = cost < 8 && (limit === 30 || gap < 22) ? this.fastFrames + 1 : 0;
          if (this.slowFrames >= 10 && this.adaptiveTier < 3) {
            this.adaptiveTier++;
            this.slowFrames = this.fastFrames = 0;
            this.resize();
          } else if (this.fastFrames >= 180 && this.adaptiveTier > 0) {
            this.adaptiveTier--;
            this.fastFrames = 0;
            this.resize();
          }
        }
        if (this.showFps && this.hud) {
          this.monitorStart || (this.monitorStart = frame);
          this.monitorFrames++;
          if (!this.hud.textContent || frame - this.monitorStart >= 500) {
            const fps = Math.round(this.monitorFrames * 1e3 / Math.max(interval, frame - this.monitorStart));
            this.hud.textContent = Math.min(limit, fps) + " FPS \xB7 " + cost.toFixed(1) + " ms \xB7 DPR " + (this.canvas.width / Math.max(1, this.canvas.clientWidth)).toFixed(2);
            this.monitorStart = frame;
            this.monitorFrames = 0;
          }
        }
        const animate = (this.screen === "home" || this.screen === "result") && now < this.sceneMotionUntil && this.quality !== "power" || this.screen === "game" && !this.paused && (this.flying.length > 0 || ((_b = (_a = this.itemBounce) == null ? void 0 : _a.until) != null ? _b : 0) > now || this.particles.length > 0 || this.shakes.some((s) => s.until > now) || this.combo >= 2 && now < this.comboUntil || ((_d = (_c = this.engine) == null ? void 0 : _c.getState().slots.length) != null ? _d : 0) >= 5 || now < this.sceneMotionUntil && (this.levelIndex === 1 && ((_e = this.boardState) == null ? void 0 : _e.snapshot.moves) === 0 || ((_g = (_f = this.boardState) == null ? void 0 : _f.snapshot.slots.length) != null ? _g : 0) >= 5));
        if (animate) {
          this.invalidate();
        } else {
          this.lastFrame = this.nextFrame = 0;
          this.monitorStart = this.monitorFrames = 0;
          this.slowFrames = this.fastFrames = 0;
          if (this.showFps) {
            clearTimeout(this.idleTimer);
            this.idleTimer = window.setTimeout(() => {
              if (!this.raf && this.hud && this.showFps) this.hud.textContent = "\u9759\u6B62 \xB7 0 FPS";
            }, 250);
          }
        }
        clearTimeout(this.toastTimer);
        if (this.toast && this.toast.until > now && !animate) {
          this.toastTimer = window.setTimeout(() => this.invalidate(), this.toast.until - now + 1);
        }
      };
      var _a;
      const ctx = canvas.getContext("2d");
      if (!ctx) throw new Error("canvas 2d unavailable");
      this.ctx = ctx;
      const dateKey = dateKeyUtc8();
      this.data = this.save.load(dateKey);
      if (this.data.dateKey !== dateKey) {
        this.data = { ...this.data, dateKey, level1Cleared: false, level2BestProgress: 0, lastLevel: null };
        this.save.save(this.data);
      }
      this.level = makeLevel1(dateKey);
      try {
        const mode = localStorage.getItem("malege.quality");
        if (QUALITY.includes(mode)) this.quality = mode;
        this.showFps = localStorage.getItem("malege.fps") === "1";
      } catch {
      }
      if (this.hud) this.hud.hidden = !this.showFps;
      this.audio.setSfx(this.data.settings.sfx);
      this.audio.setVolume((_a = this.data.settings.volume) != null ? _a : 0.8);
      if (!this.data.settings.music) this.audio.setMusic(false);
      document.addEventListener("visibilitychange", this.onVisibility);
      if (!this.data.tutorialSeen) {
        this.helpMode = "tutorial";
        this.helpPage = 0;
        this.screen = "help";
      }
      this.resize();
      globalThis.setTimeout(() => this.resize(), 60);
      globalThis.setTimeout(() => this.resize(), 320);
      if (typeof ResizeObserver !== "undefined") {
        try {
          new ResizeObserver(() => this.resize()).observe(canvas);
        } catch {
        }
      }
      void this.assets.loadManifest("./assets/manifest.json", () => {
        this.boardLayer = null;
        this.invalidate();
      }).then((ok) => {
        if (!ok) this.toast = { msg: "\u7D20\u6750\u52A0\u8F7D\u5931\u8D25\uFF0C\u5DF2\u5207\u6362\u5185\u7F6E\u753B\u98CE", until: Date.now() + 2600 };
        this.invalidate();
      });
    }
    resize() {
      const dpr = Math.min(globalThis.devicePixelRatio || 1, this.renderDpr());
      const parent = this.canvas.parentElement;
      const w = this.canvas.clientWidth || (parent == null ? void 0 : parent.clientWidth) || globalThis.innerWidth || 0;
      const h = this.canvas.clientHeight || (parent == null ? void 0 : parent.clientHeight) || globalThis.innerHeight || 0;
      if (w < 2 || h < 2) {
        globalThis.setTimeout(() => this.resize(), 80);
        return;
      }
      this.canvas.width = Math.round(w * dpr);
      this.canvas.height = Math.round(h * dpr);
      this.canvas.dataset.ready = "1";
      this.boardLayer = null;
      this.invalidate();
    }
    /** 供测试与外部调用：直接开始某一关 */
    start(levelIndex) {
      this.levelIndex = levelIndex;
      this.level = levelIndex === 1 ? makeLevel1(this.data.dateKey) : generateLevel(this.data.dateKey, { version: 3, targetCards: 216, layers: 10, maxKinds: 18 });
      this.runId = `${Date.now().toString(36)}-${Math.random().toString(36).slice(2, 8)}`;
      this.runFinished = false;
      this.score = 0;
      this.bestCombo = 0;
      this.comboUntil = 0;
      this.dangerArmed = false;
      const seed = (this.level.meta.seed ^ 2654435769) >>> 0;
      this.engine = new GameEngine(this.level, { initialItems: rollInitialItems(createRng(seed)) });
      this.flying = [];
      this.shakes = [];
      this.particles = [];
      this.toast = null;
      this.itemBounce = null;
      this.combo = 0;
      this.startedAt = Date.now();
      this.screen = "game";
      this.paused = false;
      this.computeBoard();
      this.invalidateBoard();
      this.invalidate();
      this.persistSession();
    }
    /** 是否有可续玩的当日存档 */
    hasResumable() {
      const s = this.data.session;
      return !!s && s.dateKey === this.data.dateKey && !!s.snap && s.snap.status === "playing" && s.snap.alive.length > 0;
    }
    resumeSession() {
      var _a;
      const s = this.data.session;
      if (!(s == null ? void 0 : s.snap) || s.dateKey !== this.data.dateKey) return false;
      this.levelIndex = s.level === 2 ? 2 : 1;
      this.level = this.levelIndex === 1 ? makeLevel1(this.data.dateKey) : generateLevel(this.data.dateKey, { version: (_a = s.layoutVersion) != null ? _a : 1, targetCards: 216, layers: 10, maxKinds: 18 });
      this.engine = new GameEngine(this.level, { restore: s.snap });
      this.runId = `${Date.now().toString(36)}-${Math.random().toString(36).slice(2, 8)}`;
      this.runFinished = false;
      this.score = 0;
      this.bestCombo = 0;
      this.comboUntil = 0;
      this.flying = [];
      this.shakes = [];
      this.particles = [];
      this.toast = null;
      this.itemBounce = null;
      this.combo = 0;
      this.startedAt = Date.now();
      this.screen = "game";
      this.paused = false;
      this.computeBoard();
      this.invalidateBoard();
      this.invalidate();
      return true;
    }
    persistSession() {
      if (!this.engine) return;
      const snap = this.engine.getState();
      if (snap.status !== "playing") {
        this.data.session = null;
      } else {
        this.data.session = { dateKey: this.data.dateKey, level: this.levelIndex, layoutVersion: this.level.meta.version, snap };
      }
      this.save.save(this.data);
    }
    getDebugState() {
      var _a, _b, _c, _d, _e, _f, _g, _h;
      return {
        screen: this.screen,
        level: this.levelIndex,
        dateKey: this.data.dateKey,
        status: (_b = (_a = this.engine) == null ? void 0 : _a.getStatus()) != null ? _b : "idle",
        alive: (_d = (_c = this.engine) == null ? void 0 : _c.getState().alive.length) != null ? _d : 0,
        slots: (_f = (_e = this.engine) == null ? void 0 : _e.getState().slots.length) != null ? _f : 0,
        items: (_h = (_g = this.engine) == null ? void 0 : _g.getState().items) != null ? _h : null,
        motion: this.profile(),
        settings: this.data.settings,
        particles: this.particles.length,
        score: this.score,
        combo: this.combo,
        bestCombo: this.bestCombo,
        horses: this.data.horses.length,
        rewardedClears: this.data.rewardedClears.length,
        tutorialSeen: this.data.tutorialSeen,
        helpPage: this.helpPage,
        helpMode: this.helpMode,
        lastResult: this.lastResult
      };
    }
    /** 暴露给自动化测试的点击入口（逻辑坐标） */
    tapAt(x, y) {
      this.invalidate();
      this.sceneMotionUntil = Date.now() + 900;
      this.audio.unlock();
      if (this.audio.musicOn) this.audio.startBgm();
      const btn = this.buttons.find((b) => x >= b.x && x <= b.x + b.w && y >= b.y && y <= b.y + b.h);
      if (btn) {
        this.onButton(btn.id);
        return;
      }
      if (this.screen === "game" && this.engine) this.hitCard(x, y);
    }
    /** 测试用：棋盘状态（含图案、幸运标记、是否可点） */
    getDebugBoard() {
      if (!this.engine) return [];
      const alive = this.engine.getState().alive;
      return alive.map((c) => ({ id: c.id, kind: c.kind, layer: c.layer, lucky: !!c.lucky, clickable: this.engine.isClickable(c.id) }));
    }
    /** 测试用：按生成器记录的合法解顺序点牌，用于快速验证胜利结算 */
    debugPlaySolution() {
      if (!this.engine) return 0;
      let picked = 0;
      for (const id of this.level.meta.solution) {
        if (!this.engine || this.engine.getStatus() !== "playing") break;
        if (!this.engine.isClickable(id)) continue;
        const events = this.engine.pick(id);
        if (events.some((e) => e.type === "picked")) picked++;
        this.handleEvents(events);
      }
      return picked;
    }
    /** 测试用：返回当前可点卡牌的屏幕矩形（逻辑坐标），供外部用真实鼠标事件点击 */
    getClickableRects() {
      if (!this.engine) return [];
      return this.engine.availableIds().map((id) => {
        const card = this.engine.getState().alive.find((c) => c.id === id);
        const r = this.cardRect(card);
        return { id, x: r.x + r.w / 2, y: r.y + r.h / 2, w: r.w, h: r.h };
      });
    }
    /** 测试用：返回当前按钮的屏幕矩形 */
    getButtons() {
      return this.buttons.map((b) => ({ id: b.id, x: b.x + b.w / 2, y: b.y + b.h / 2, w: b.w, h: b.h }));
    }
    onButton(id) {
      this.audio.play("click");
      if (id === "start") {
        this.start(1);
        return;
      }
      if (id === "continue") {
        this.resumeSession();
        return;
      }
      if (id === "again") {
        this.start(this.levelIndex);
        return;
      }
      if (id === "next") {
        this.start(2);
        return;
      }
      if (id === "home") {
        this.closeHelp();
        this.screen = "home";
        this.engine = null;
        this.paused = false;
        return;
      }
      if (id === "collection") {
        this.screen = "collection";
        return;
      }
      if (id === "helpNext") {
        if (this.helpPage < 5) this.helpPage++;
        else {
          this.closeHelp();
          this.screen = "home";
        }
        return;
      }
      if (id === "helpPrev") {
        this.helpPage = Math.max(0, this.helpPage - 1);
        return;
      }
      if (id === "helpSkip" || id === "helpClose") {
        this.closeHelp();
        this.screen = "home";
        return;
      }
      if (id === "volume") {
        const levels = [0.4, 0.6, 0.8, 1];
        const at = levels.findIndex((v) => Math.abs(v - this.data.settings.volume) < 0.01);
        this.data.settings.volume = levels[(at + 1) % levels.length];
        this.audio.setVolume(this.data.settings.volume);
        this.save.save(this.data);
        return;
      }
      if (id === "gameMusic") {
        this.data.settings.music = !this.data.settings.music;
        this.audio.setMusic(this.data.settings.music);
        this.save.save(this.data);
        return;
      }
      if (id === "settingsBack") {
        this.screen = this.settingsFromGame ? "game" : "home";
        return;
      }
      if (id === "settings") {
        this.settingsFromGame = this.screen === "game";
        this.screen = "settings";
        return;
      }
      if (id === "help") {
        this.helpMode = "manual";
        this.helpPage = 0;
        this.screen = "help";
        return;
      }
      if (id === "pause") {
        this.paused = true;
        return;
      }
      if (id === "share") {
        this.screen = "poster";
        return;
      }
      if (id === "savePoster") {
        this.savePoster();
        return;
      }
      if (id === "backResult") {
        this.screen = "result";
        return;
      }
      if (id === "resume") {
        this.paused = false;
        return;
      }
      if (id === "quality" || id === "fps") {
        if (id === "quality") {
          this.quality = QUALITY[(QUALITY.indexOf(this.quality) + 1) % QUALITY.length];
          this.adaptiveTier = this.slowFrames = this.fastFrames = 0;
          this.resize();
        } else {
          this.showFps = !this.showFps;
          this.monitorStart = 0;
          if (this.hud) {
            this.hud.hidden = !this.showFps;
            this.hud.textContent = "";
          }
        }
        try {
          localStorage.setItem("malege.quality", this.quality);
          localStorage.setItem("malege.fps", this.showFps ? "1" : "0");
        } catch {
        }
        return;
      }
      if (id.startsWith("toggle:")) {
        const key = id.slice(7);
        this.data.settings[key] = !this.data.settings[key];
        this.save.save(this.data);
        if (key === "music") this.audio.setMusic(this.data.settings.music);
        if (key === "sfx") this.audio.setSfx(this.data.settings.sfx);
        return;
      }
      if (this.engine && id.startsWith("item:")) {
        this.itemBounce = { id, until: Date.now() + 160 };
        const which = id.slice(5);
        const events = which === "undo" ? this.engine.useUndo() : which === "stash" ? this.engine.useStash() : this.engine.useShuffle();
        this.handleEvents(events);
      }
    }
    /** 退出教程/说明：教程首次看完或跳过后记为已看，不再自动打断 */
    closeHelp() {
      if (this.helpMode === "tutorial" && !this.data.tutorialSeen) {
        this.data.tutorialSeen = true;
        this.save.save(this.data);
      }
      this.helpMode = "manual";
      this.helpPage = 0;
    }
    computeBoard() {
      const cards = this.level.cards;
      const minX = Math.min(...cards.map((c) => c.x));
      const maxX = Math.max(...cards.map((c) => c.x));
      const minY = Math.min(...cards.map((c) => c.y));
      const maxY = Math.max(...cards.map((c) => c.y));
      const spanX = (maxX - minX) / 2 + 1;
      const spanY = (maxY - minY) / 2 + 1;
      const availW = W - 104;
      const availH = 710;
      const cardW = Math.min(92, availW / spanX, availH / spanY);
      const boardW = spanX * cardW;
      const boardH = spanY * cardW;
      this.board = { x: (W - boardW) / 2, y: 258 + (availH - boardH) / 2, cardW, minX, minY };
    }
    cardRect(c) {
      const w = this.board.cardW;
      const x = this.board.x + (c.x - this.board.minX) / 2 * w;
      const y = this.board.y + (c.y - this.board.minY) / 2 * w;
      return { x, y, w, h: w };
    }
    slotRect(i) {
      const w = 78;
      const gap = 10;
      const total = 7 * w + 6 * gap;
      const x0 = (W - total) / 2;
      return { x: x0 + i * (w + gap), y: H - 303, w, h: w };
    }
    hitCard(px, py) {
      var _a;
      if (!this.engine || this.paused) return;
      for (const card of this.getBoardState().hitOrder) {
        const r = this.cardRect(card);
        if (px >= r.x && px <= r.x + r.w && py >= r.y && py <= r.y + r.h) {
          const from = this.cardRect(card);
          const events = this.engine.pick(card.id);
          if (((_a = events[0]) == null ? void 0 : _a.type) === "blocked") {
            this.shakes.push({ id: card.id, until: Date.now() + 260 });
            this.toast = { msg: "\u8FD9\u5F20\u88AB\u538B\u4F4F\u4E86", until: Date.now() + 900 };
            return;
          }
          const idx = this.engine.getState().slots.findIndex((c) => c.id === card.id);
          const to = this.slotRect(Math.max(0, idx));
          this.flying.push({ card, fromX: from.x, fromY: from.y, toX: to.x, toY: to.y, start: Date.now(), dur: this.profile().flyMs });
          this.handleEvents(events);
          return;
        }
      }
    }
    handleEvents(events) {
      var _a, _b, _c;
      if (events.some((e) => e.type === "picked" || e.type === "itemUsed")) this.invalidateBoard();
      let matchedNow = false;
      for (const e of events) {
        if (e.type === "picked") this.audio.play("pick");
        if (e.type === "blocked") this.audio.play("blocked");
        if (e.type === "matched") {
          matchedNow = true;
          const now = Date.now();
          this.combo = now <= this.comboUntil ? this.combo + 1 : 1;
          this.comboUntil = now + 5e3;
          this.bestCombo = Math.max(this.bestCombo, this.combo);
          this.score += 10 * Math.min(this.combo, 5) + (e.lucky ? 15 : 0) + (e.rescue ? 25 : 0);
          this.audio.play("match", Math.min(this.combo, 4));
          this.haptic("light");
          const slot = this.slotRect(3);
          if (this.profile().decorations) this.particles.push({ x: slot.x, y: slot.y, start: now, color: e.lucky ? "#F2B134" : THEME.gold });
          if (this.combo >= 2) this.audio.play("combo");
          if (e.lucky) {
            this.audio.play("lucky");
            this.toast = { msg: "\u5E78\u8FD0\u9A6C\u724C +15", until: now + 1100 };
          }
          if (e.rescue) {
            this.audio.play("rescue");
            this.haptic("heavy");
            this.toast = { msg: pickRescueLine(this.score + this.combo), until: now + 1400 };
          } else if (!e.lucky && this.combo >= 2 && this.profile().comboToast) {
            this.toast = { msg: this.combo >= 3 ? `\u8FDE\u51FB \xD7${this.combo}\uFF01\u4E07\u9A6C\u5954\u817E\uFF01` : "\u9A6C\u4E0D\u505C\u8E44\uFF01", until: now + 900 };
          }
        }
        if (e.type === "itemUsed") this.audio.play("item");
        if (e.type === "itemRejected") this.toast = { msg: (_a = e.detail) != null ? _a : "\u9053\u5177\u4E0D\u53EF\u7528", until: Date.now() + 1100 };
        if (e.type === "won") {
          this.audio.play("win");
          this.finish(true);
        }
        if (e.type === "lost") {
          this.audio.play("lose");
          this.finish(false);
        }
      }
      if (!matchedNow) {
        if (Date.now() > this.comboUntil) this.combo = 0;
      }
      const slots = (_c = (_b = this.engine) == null ? void 0 : _b.getState().slots.length) != null ? _c : 0;
      if (slots >= 6 && !this.dangerArmed) {
        this.dangerArmed = true;
        this.audio.play("danger");
        this.toast = { msg: "\u5361\u69FD\u544A\u6025\uFF01\u8BD5\u8BD5\u9053\u5177", until: Date.now() + 1200 };
      } else if (slots < 6) {
        this.dangerArmed = false;
      }
      this.persistSession();
    }
    profile() {
      return motionProfile(this.quality === "power" ? { ...this.data.settings, reduceMotion: true } : this.data.settings);
    }
    haptic(kind = "light") {
      var _a;
      if (!this.data.settings.haptics) return;
      const nav = globalThis.navigator;
      if (nav && typeof nav.vibrate === "function") {
        nav.vibrate(kind === "heavy" ? 28 : 12);
        return;
      }
      const wxApi = globalThis.wx;
      (_a = wxApi == null ? void 0 : wxApi.vibrateShort) == null ? void 0 : _a.call(wxApi, { type: kind === "heavy" ? "heavy" : "light" });
    }
    finish(won) {
      var _a, _b, _c;
      if (this.runFinished) return;
      this.runFinished = true;
      const st = (_a = this.engine) == null ? void 0 : _a.getState();
      const cleared = this.level.cards.length - ((_b = st == null ? void 0 : st.alive.length) != null ? _b : 0);
      const progress = Math.round(cleared / this.level.cards.length * 100);
      const ms = Date.now() - this.startedAt;
      const clearId = clearIdFor(this.data.dateKey, this.levelIndex, this.runId || String(this.startedAt));
      const reward = grantClearReward(this.data, { clearId, levelIndex: this.levelIndex, won });
      this.data.attempts++;
      if (this.levelIndex === 1 && won) this.data.level1Cleared = true;
      if (this.levelIndex === 2) {
        this.data.level2BestProgress = Math.max(this.data.level2BestProgress, progress);
        if (won) this.data.level2BestMs = this.data.level2BestMs ? Math.min(this.data.level2BestMs, ms) : ms;
      }
      const line = won ? pickWinLine(this.data.attempts + progress) : pickFailLine(progress, this.data.attempts, (_c = st == null ? void 0 : st.alive.length) != null ? _c : 0);
      this.lastResult = {
        won,
        progress,
        ms,
        score: this.score,
        line,
        reward,
        clears: this.data.horses.length,
        bestCombo: this.bestCombo
      };
      if (reward.granted) {
        this.audio.play("reward");
        if (reward.isNewSpecies) this.audio.play("unlock");
      }
      this.save.save(this.data);
      this.screen = "result";
      this.invalidate();
    }
    invalidateBoard() {
      this.boardState = null;
      this.boardLayer = null;
    }
    getBoardState() {
      if (!this.boardState && this.engine) {
        const snapshot = this.engine.getState();
        const hitOrder = [...snapshot.alive].sort((a, b) => b.layer - a.layer);
        this.boardState = {
          snapshot,
          clickable: new Set(this.engine.availableIds()),
          hitOrder,
          paintOrder: hitOrder.slice().reverse()
        };
      }
      return this.boardState;
    }
    renderDpr() {
      if (this.quality === "high") return 2.5;
      if (this.quality === "smooth" || this.quality === "power") return 1;
      const mobile = matchMedia("(pointer: coarse)").matches || innerWidth <= 600;
      return this.adaptiveTier >= 2 ? 1 : this.adaptiveTier === 1 ? 1.25 : mobile ? 1.5 : 2;
    }
    frameLimit() {
      return this.quality === "power" || this.quality === "auto" && this.adaptiveTier >= 3 ? 30 : 60;
    }
    invalidate() {
      if (document.hidden || this.raf) return;
      this.raf = requestAnimationFrame(this.loop);
    }
    /** 测试用：把所有图案画成网格，用于人工核验剪影是否可辨 */
    debugArtGrid() {
      this.screen = "help";
      this.debugGridMode = true;
      const ctx = this.ctx;
      const kinds = Object.keys(KIND_LABEL);
      const draw = () => {
        const scale = this.canvas.width / W;
        ctx.setTransform(scale, 0, 0, scale, 0, 0);
        ctx.fillStyle = "#FFF7E8";
        ctx.fillRect(0, 0, W, H);
        const cols = 4;
        const cell = 170;
        kinds.forEach((k, i) => {
          const x = 20 + i % cols * cell;
          const y = 40 + Math.floor(i / cols) * cell;
          drawCardFace(ctx, x, y, 140, 140, k, false, this.assets);
          text(ctx, k, x + 70, y + 152, 16, "#3A2E27");
        });
      };
      draw();
    }
    drawArtGrid(ctx) {
      const kinds = Object.keys(KIND_LABEL);
      ctx.fillStyle = "#FFF7E8";
      ctx.fillRect(0, 0, W, H);
      const cols = 4;
      const cell = 170;
      kinds.forEach((k, i) => {
        const x = 20 + i % cols * cell;
        const y = 40 + Math.floor(i / cols) * cell;
        drawCardFace(ctx, x, y, 140, 140, k, false, this.assets);
        text(ctx, k, x + 70, y + 152, 16, "#3A2E27");
      });
    }
    destroy() {
      cancelAnimationFrame(this.raf);
      clearTimeout(this.toastTimer);
      clearTimeout(this.idleTimer);
      document.removeEventListener("visibilitychange", this.onVisibility);
      this.audio.setBackground(true);
    }
    // ---------- rendering ----------
    render(now) {
      var _a;
      const ctx = this.ctx;
      ctx.setTransform(this.canvas.width / W, 0, 0, this.canvas.height / H, 0, 0);
      if (this.screen === "home") this.paintBackground(ctx, "home");
      else if (this.screen === "game") this.paintBackground(ctx, "field");
      else if (this.screen === "result") this.paintBackground(ctx, ((_a = this.lastResult) == null ? void 0 : _a.won) ? "win" : "lose");
      else this.paintBackground(ctx, "field");
      this.buttons = [];
      if (this.debugGridMode) {
        this.drawArtGrid(ctx);
        return;
      }
      if (this.screen === "home") this.renderHome(ctx, now);
      else if (this.screen === "game") this.renderGame(ctx, now);
      else if (this.screen === "collection") this.renderCollection(ctx);
      else if (this.screen === "settings") this.renderSettings(ctx);
      else if (this.screen === "help") this.renderHelp(ctx);
      else if (this.screen === "poster") this.renderPoster(ctx);
      else this.renderResult(ctx, now);
      if (this.screen !== "poster") this.renderToast(ctx, now);
    }
    paintBackground(ctx, variant = "field") {
      const bgName = variant === "win" ? "victory" : variant === "lose" ? "failure" : variant === "field" ? "game" : "home";
      const img = this.assets.background(bgName);
      if (img) {
        const scale = Math.max(W / img.width, H / img.height);
        const dw = img.width * scale;
        const dh = img.height * scale;
        ctx.drawImage(img, (W - dw) / 2, (H - dh) / 2, dw, dh);
        return;
      }
      drawLandscape(ctx, W, H, variant, Date.now());
    }
    button(ctx, id, b) {
      var _a;
      const primary = (_a = b.primary) != null ? _a : false;
      this.springPanel(ctx, b.x, b.y, b.w, b.h, 32, primary);
      const icon = b.icon ? this.assets.uiImage(b.icon) : void 0;
      const size = b.w < 230 ? 25 : 31;
      if (icon) {
        const side = Math.min(32, b.h * 0.42);
        ctx.drawImage(icon, b.x + 15, b.y + (b.h - side) / 2, side, side);
      }
      text(ctx, b.label, b.x + b.w / 2 + (icon ? 17 : 0), b.y + b.h / 2, size, THEME.ink);
      this.buttons.push({ id, x: b.x, y: b.y, w: b.w, h: b.h, label: b.label, kind: primary ? "primary" : "ghost" });
    }
    renderHome(ctx, now) {
      const bob = Math.sin(now / 620) * 5;
      const logo = this.assets.logo();
      if (logo) {
        const w = 470;
        const h = logo.height / logo.width * w;
        ctx.drawImage(logo, (W - w) / 2, 88 + bob, w, h);
      } else {
        drawLogo(ctx, W / 2, 300 + bob, 1);
      }
      const horseDrawn = drawHorse(ctx, this.assets, "idle", W / 2, 700, 230);
      if (!horseDrawn) {
        ctx.save();
        ctx.translate(W / 2, 610 + bob);
        ctx.fillStyle = "#F6E2C8";
        roundRect(ctx, -110, -80, 220, 160, 76);
        ctx.fill();
        ctx.restore();
      }
      this.springPanel(ctx, 91, 704, 568, 131, 31);
      text(ctx, "\u7B2C\u4E00\u5173\u6559\u4F60\u517B\u9A6C\uFF0C\u7B2C\u4E8C\u5173\u8BA9\u4F60\u53D8\u6210\u725B\u9A6C", W / 2, 736, 26, "rgba(58,46,39,0.78)");
      text(ctx, `\u4ECA\u65E5\u6311\u6218 ${this.data.dateKey}`, W / 2, 780, 24, "rgba(58,46,39,0.7)");
      text(ctx, `\u6700\u4F73\u8FDB\u5EA6 ${this.data.level2BestProgress}% \xB7 \u6311\u6218 ${this.data.attempts} \u6B21 \xB7 \u9A6C\u573A ${ranchCount(this.data)} \u5339`, W / 2, 814, 21, "rgba(58,46,39,0.62)");
      const canResume = this.hasResumable();
      if (canResume) {
        this.button(ctx, "continue", { x: (W - 400) / 2, y: 858, w: 400, h: 104, label: "\u7EE7\u7EED\u4E0A\u4E00\u5C40", primary: true });
        this.button(ctx, "start", { x: (W - 400) / 2, y: 974, w: 400, h: 78, label: "\u91CD\u65B0\u5F00\u59CB" });
      } else {
        this.button(ctx, "start", { x: (W - 400) / 2, y: 872, w: 400, h: 104, label: "\u5F00\u59CB\u6311\u6218", primary: true });
      }
      const y2 = canResume ? 1064 : 994;
      this.button(ctx, "collection", { x: (W - 400) / 2, y: y2, w: 192, h: 80, label: `\u56FE\u9274 ${unlockedCount(this.data)}/12`, icon: "trophy" });
      this.button(ctx, "settings", { x: (W - 400) / 2 + 208, y: y2, w: 192, h: 80, label: "\u8BBE\u7F6E", icon: "settings" });
      this.button(ctx, "help", { x: (W - 400) / 2, y: y2 + 92, w: 400, h: 68, label: "\u73A9\u6CD5\u8BF4\u660E" });
      text(ctx, this.assets.fromUserPack ? "" : "\u5F00\u53D1\u9884\u89C8\u7248 \xB7 \u7A0B\u5E8F\u5316\u5360\u4F4D\u7F8E\u672F", W / 2, 1262, 20, "rgba(58,46,39,0.5)");
    }
    renderGame(ctx, now) {
      var _a, _b;
      const st = (_a = this.getBoardState()) == null ? void 0 : _a.snapshot;
      if (!st) return;
      const logo = this.assets.logo();
      if (logo) ctx.drawImage(logo, 183, 9, 366, 366 * logo.height / logo.width);
      this.springCircle(ctx, "gameMusic", this.data.settings.music ? "\u266A" : "\u266B", 602, 35, false);
      this.springCircle(ctx, "settings", "\u2699", 676, 35, false);
      this.springPanel(ctx, 67, 182, 616, 61, 30);
      text(ctx, this.levelIndex === 1 ? "\u7B2C 1 \u5173 \xB7 \u5C0F\u9A6C\u8BD5\u70BC" : "\u7B2C 2 \u5173 \xB7 \u4E07\u9A6C\u5954\u817E", 105, 213, 29, "#694120", "left");
      ctx.fillStyle = "#d4b586";
      ctx.fillRect(409, 197, 1.5, 32);
      text(ctx, "\u5269\u4F59", 461, 213, 23, "#825a34");
      text(ctx, String(st.alive.length), 515, 213, 29, "#bd6425");
      this.springCircle(ctx, "pause", "\u2161", 614, 185, true);
      if (this.paused) {
        ctx.save();
        ctx.fillStyle = "rgba(20,16,12,0.55)";
        ctx.fillRect(0, 0, W, H);
        ctx.restore();
        this.springPanel(ctx, 120, 432, 510, 425, 40);
        text(ctx, "\u7267\u573A\u4F11\u606F\u4E2D", W / 2, 530, 53, THEME.ink);
        this.button(ctx, "resume", { x: (W - 320) / 2, y: 620, w: 320, h: 100, label: "\u7EE7\u7EED", primary: true });
        this.button(ctx, "home", { x: (W - 320) / 2, y: 748, w: 320, h: 88, label: "\u8FD4\u56DE\u9996\u9875", icon: "home" });
        return;
      }
      const nowMs = Date.now();
      this.shakes = this.shakes.filter((shake) => shake.until > nowMs);
      const drawCards = (target) => {
        var _a2;
        const clickable = this.getBoardState().clickable;
        for (const card of this.getBoardState().paintOrder) {
          const r = this.cardRect(card);
          const dimmed = !clickable.has(card.id);
          const image = dimmed ? (_a2 = this.assets.shaded(card.kind)) != null ? _a2 : this.assets.image(card.kind) : this.assets.image(card.kind);
          if (image) {
            target.drawImage(image, r.x, r.y, r.w, r.h);
            if (dimmed && !this.assets.shaded(card.kind)) {
              roundRect(target, r.x + 2, r.y + 2, r.w - 4, r.h - 4, r.w * 0.16);
              target.fillStyle = "rgba(63,45,27,.32)";
              target.fill();
            }
          } else drawCardFace(target, r.x, r.y, r.w, r.h, card.kind, false, this.assets);
          if (card.lucky) {
            target.save();
            const cx = r.x + r.w - r.w * 0.16;
            const cy = r.y + r.w * 0.16;
            target.fillStyle = "rgba(242,177,52,0.92)";
            target.beginPath();
            target.arc(cx, cy, r.w * 0.14, 0, Math.PI * 2);
            target.fill();
            target.strokeStyle = "#FFF7E8";
            target.lineWidth = 2;
            target.stroke();
            text(target, "\u2605", cx, cy, r.w * 0.16, "#7a4a12");
            target.restore();
          }
        }
      };
      if (this.shakes.length) {
        drawCards(ctx);
      } else {
        if (!this.boardLayer) {
          const layer = document.createElement("canvas");
          layer.width = this.canvas.width;
          layer.height = this.canvas.height;
          const layerCtx = layer.getContext("2d");
          if (layerCtx) {
            layerCtx.setTransform(layer.width / W, 0, 0, layer.height / H, 0, 0);
            drawCards(layerCtx);
            this.boardLayer = layer;
          }
        }
        if (this.boardLayer) ctx.drawImage(this.boardLayer, 0, 0, W, H);
        else drawCards(ctx);
      }
      if (this.levelIndex === 1 && st.moves === 0) {
        const first2 = (_b = this.engine) == null ? void 0 : _b.availableIds()[0];
        if (first2 !== void 0) {
          const card = st.alive.find((c) => c.id === first2);
          if (card) {
            const r = this.cardRect(card);
            const pulse = 0.5 + 0.5 * Math.sin(now / 260);
            ctx.save();
            ctx.globalAlpha = 0.35 + 0.45 * pulse;
            ctx.strokeStyle = THEME.gold;
            ctx.lineWidth = 8;
            roundRect(ctx, r.x - 8, r.y - 8, r.w + 16, r.h + 16, 18);
            ctx.stroke();
            ctx.restore();
            text(ctx, "\u70B9\u8FD9\u4E00\u5F20", r.x + r.w / 2, r.y - 34, 26, "#FFFFFF");
          }
        }
      }
      const danger = st.slots.length >= 5;
      const first = this.slotRect(0);
      const last = this.slotRect(6);
      this.springPanel(ctx, first.x - 20, first.y - 22, last.x + last.w - first.x + 40, first.h + 44, 40, true);
      for (let i = 0; i < 7; i++) {
        const r = this.slotRect(i);
        roundRect(ctx, r.x, r.y, r.w, r.h, 19);
        ctx.fillStyle = danger && i >= 5 ? "rgba(176,92,51,.31)" : "rgba(100,124,55,.23)";
        ctx.fill();
        ctx.lineWidth = 1.8;
        ctx.strokeStyle = "rgba(251,255,221,.62)";
        ctx.stroke();
      }
      if (danger) {
        const pulse = 0.55 + 0.45 * Math.sin(now / 180);
        ctx.save();
        ctx.globalAlpha = 0.35 + 0.45 * pulse;
        ctx.strokeStyle = st.slots.length >= 6 ? "#E4572E" : "#F2B134";
        ctx.lineWidth = 8;
        roundRect(ctx, first.x - 26, first.y - 28, last.x + last.w - first.x + 52, first.h + 56, 46);
        ctx.stroke();
        ctx.restore();
        text(ctx, st.slots.length >= 6 ? "\u5361\u69FD\u544A\u6025\uFF01" : "\u5361\u69FD\u7D27\u5F20", W / 2, H - 350, 24, THEME.danger);
      }
      if (this.combo >= 2 && now < this.comboUntil) {
        const k = Math.min(1, (this.comboUntil - now) / 250);
        ctx.save();
        ctx.globalAlpha = 0.92 * k;
        ctx.fillStyle = "rgba(228,87,46,0.9)";
        roundRect(ctx, 34, 300, 200, 62, 31);
        ctx.fill();
        text(ctx, `\u8FDE\u51FB \xD7${this.combo}`, 134, 331, 30, "#FFF7E8");
        ctx.restore();
      }
      this.particles = this.particles.filter((p) => now - p.start < 620);
      for (const p of this.particles) {
        const t = (now - p.start) / 620;
        ctx.save();
        ctx.globalAlpha = 1 - t;
        ctx.strokeStyle = p.color;
        ctx.lineWidth = 6 * (1 - t) + 1;
        ctx.beginPath();
        ctx.arc(p.x + 43, p.y + 43, 40 + t * 120, 0, Math.PI * 2);
        ctx.stroke();
        ctx.restore();
      }
      this.flying = this.flying.filter((f) => nowMs - f.start < f.dur);
      for (const f of this.flying) {
        const t = Math.min(1, (nowMs - f.start) / f.dur);
        const e = 1 - Math.pow(1 - t, 3);
        const x = f.fromX + (f.toX - f.fromX) * e;
        const y = f.fromY + (f.toY - f.fromY) * e;
        const w = this.board.cardW + (this.slotRect(0).w - this.board.cardW) * e - Math.sin(Math.min(1, t * 4) * Math.PI) * 4;
        const end = this.slotRect(0).w;
        drawCardFace(ctx, x + (this.board.cardW - w) / 2 * (1 - e), y - Math.sin(Math.PI * t) * 20 + (end - w) * e / 2, w, w, f.card.kind, false, this.assets);
      }
      st.slots.forEach((card, i) => {
        if (this.flying.some((f) => f.card.id === card.id)) return;
        const s = this.slotRect(i);
        drawCardFace(ctx, s.x, s.y, s.w, s.h, card.kind, false, this.assets);
      });
      if (st.stash.length > 0) {
        text(ctx, `\u4E34\u65F6\u533A ${st.stash.length}`, 40, H - 330, 26, "rgba(58,46,39,0.7)", "left");
      }
      const tools = [
        { key: "undo", label: "\u64A4\u56DE", symbol: "\u21B6" },
        { key: "stash", label: "\u79FB\u51FA", symbol: "\u2193" },
        { key: "shuffle", label: "\u6D17\u724C", symbol: "\u21C4" }
      ];
      tools.forEach(({ key, label, symbol }, i) => {
        var _a2;
        const id = "item:" + key;
        const x = 50 + i * 224;
        const y = 1162;
        const bounce = ((_a2 = this.itemBounce) == null ? void 0 : _a2.id) === id ? Math.max(0, this.itemBounce.until - now) / 160 : 0;
        const dy = Math.sin(bounce * Math.PI) * 4;
        this.springPanel(ctx, x, y + dy, 201, 72, 36);
        text(ctx, symbol, x + 47, y + 35 + dy, 33, "#885629");
        text(ctx, label, x + 119, y + 36 + dy, 29, "#714423");
        ctx.beginPath();
        ctx.arc(x + 181, y + 7 + dy, 18, 0, Math.PI * 2);
        ctx.fillStyle = st.items[key] ? "#e66a49" : "#a59881";
        ctx.fill();
        ctx.lineWidth = 2.5;
        ctx.strokeStyle = "#fff2cd";
        ctx.stroke();
        text(ctx, String(st.items[key]), x + 181, y + 7 + dy, 22, "#fff");
        this.buttons.push({ id, x, y, w: 201, h: 72, label, kind: "ghost" });
      });
    }
    springPanel(ctx, x, y, w, h, radius, green = false) {
      ctx.save();
      const fill = ctx.createLinearGradient(0, y, 0, y + h);
      fill.addColorStop(0, green ? "rgba(225,238,179,.76)" : "#fff8e5");
      fill.addColorStop(1, green ? "rgba(189,212,131,.80)" : "#efd2a0");
      roundRect(ctx, x, y + 4, w, h, radius);
      ctx.fillStyle = green ? "rgba(66,91,40,.22)" : "#ad7843";
      ctx.fill();
      roundRect(ctx, x, y, w, h, radius);
      ctx.fillStyle = fill;
      ctx.fill();
      ctx.strokeStyle = green ? "#eff7c9" : "#d5aa69";
      ctx.lineWidth = 2.5;
      ctx.stroke();
      roundRect(ctx, x + 4, y + 4, w - 8, h - 8, radius - 4);
      ctx.strokeStyle = "rgba(255,255,237,.84)";
      ctx.lineWidth = 1.6;
      ctx.stroke();
      ctx.restore();
    }
    springCircle(ctx, id, symbol, x, y, green) {
      const w = green ? 65 : 52;
      const h = green ? 53 : 52;
      if (green) {
        roundRect(ctx, x, y, w, h, 27);
        ctx.fillStyle = "#9aa85b";
        ctx.fill();
        ctx.lineWidth = 2;
        ctx.strokeStyle = "#768842";
        ctx.stroke();
      } else this.springPanel(ctx, x, y, w, h, 26);
      text(ctx, symbol, x + w / 2, y + h / 2, 30, green ? "#fff8dc" : "#865525");
      this.buttons.push({ id, x, y, w, h, label: symbol, kind: "ghost" });
    }
    /** 页面标题：浅色背景上给一层奶油底，保证可读 */
    titleBadge(ctx, label, y) {
      ctx.save();
      ctx.font = '700 46px "PingFang SC","Microsoft YaHei",system-ui,sans-serif';
      const w = ctx.measureText(label).width + 76;
      ctx.fillStyle = "rgba(255,247,232,0.92)";
      roundRect(ctx, (W - w) / 2, y - 44, w, 88, 44);
      ctx.fill();
      ctx.strokeStyle = "rgba(58,46,39,0.18)";
      ctx.lineWidth = 3;
      ctx.stroke();
      ctx.restore();
      text(ctx, label, W / 2, y, 46, THEME.brown);
    }
    renderCollection(ctx) {
      this.titleBadge(ctx, "\u9A6C\u5339\u56FE\u9274", 96);
      text(ctx, `\u56FE\u9274 ${unlockedCount(this.data)} / 12 \xB7 \u9A6C\u573A ${ranchCount(this.data)} \u5339`, W / 2, 166, 22, "rgba(58,46,39,0.72)");
      const states = horseStates(this.data);
      const cols = 3;
      const cellW = 200;
      const cellH = 200;
      const gapX = 24;
      const gapY = 22;
      const x0 = (W - (cols * cellW + (cols - 1) * gapX)) / 2;
      const horseNames = ["idle", "happy", "surprised", "angry", "sleep", "king"];
      states.forEach((h, i) => {
        const cx = x0 + i % cols * (cellW + gapX);
        const cy = 210 + Math.floor(i / cols) * (cellH + gapY);
        ctx.save();
        ctx.fillStyle = h.unlocked ? "rgba(255,247,232,0.98)" : "rgba(255,247,232,0.72)";
        roundRect(ctx, cx, cy, cellW, cellH, 26);
        ctx.fill();
        ctx.strokeStyle = h.unlocked ? "rgba(198,150,172,0.9)" : "rgba(58,46,39,0.12)";
        ctx.lineWidth = 3;
        ctx.stroke();
        if (h.unlocked) {
          drawHorse(ctx, this.assets, horseNames[i % horseNames.length], cx + cellW / 2, cy + 138, 96);
        } else {
          ctx.fillStyle = "rgba(58,46,39,0.08)";
          ctx.beginPath();
          ctx.arc(cx + cellW / 2, cy + 82, 44, 0, Math.PI * 2);
          ctx.fill();
          text(ctx, "\uFF1F", cx + cellW / 2, cy + 82, 44, "rgba(58,46,39,0.35)");
        }
        text(ctx, h.unlocked ? h.name : "\u672A\u89E3\u9501", cx + cellW / 2, cy + 158, 22, h.unlocked ? THEME.ink : "rgba(58,46,39,0.55)");
        text(ctx, h.unlocked ? h.desc.slice(0, 8) : h.progressText, cx + cellW / 2, cy + 184, 15, "rgba(58,46,39,0.55)");
        ctx.restore();
      });
      this.button(ctx, "home", { x: (W - 300) / 2, y: H - 170, w: 300, h: 92, label: "\u8FD4\u56DE\u9996\u9875" });
    }
    renderSettings(ctx) {
      this.titleBadge(ctx, "\u8BBE\u7F6E", 110);
      const rows = [
        ["music", "\u80CC\u666F\u97F3\u4E50"],
        ["sfx", "\u97F3\u6548"],
        ["haptics", "\u9707\u52A8"],
        ["reduceMotion", "\u51CF\u5C11\u52A8\u6001\u6548\u679C"]
      ];
      rows.forEach(([key, label], i) => {
        const y = 230 + i * 112;
        ctx.save();
        ctx.fillStyle = THEME.panel;
        roundRect(ctx, 70, y, W - 140, 96, 24);
        ctx.fill();
        ctx.restore();
        text(ctx, label, 110, y + 48, 30, THEME.ink, "left");
        const on = this.data.settings[key];
        this.button(ctx, `toggle:${key}`, { x: W - 250, y: y + 14, w: 150, h: 68, label: on ? "\u5F00" : "\u5173", primary: on });
      });
      this.button(ctx, "volume", { x: 70, y: 790, w: W - 140, h: 72, label: `\u97F3\u91CF\uFF1A${Math.round(this.data.settings.volume * 100)}%` });
      this.button(ctx, "quality", { x: 70, y: 880, w: 290, h: 72, label: "\u753B\u8D28\uFF1A" + QUALITY_LABEL[this.quality] });
      this.button(ctx, "fps", { x: 390, y: 880, w: 290, h: 72, label: "FPS\uFF1A" + (this.showFps ? "\u5F00" : "\u5173") });
      text(ctx, "\u5B58\u6863\u7248\u672C v1 \xB7 \u6570\u636E\u4EC5\u4FDD\u5B58\u5728\u672C\u673A", W / 2, H - 260, 22, "rgba(58,46,39,0.6)");
      this.button(ctx, "settingsBack", { x: (W - 300) / 2, y: H - 200, w: 300, h: 92, label: this.settingsFromGame ? "\u8FD4\u56DE\u6E38\u620F" : "\u8FD4\u56DE\u9996\u9875" });
    }
    renderHelp(ctx) {
      const tutorial = this.helpMode === "tutorial";
      this.titleBadge(ctx, tutorial ? "\u65B0\u624B\u6559\u7A0B" : "\u73A9\u6CD5\u8BF4\u660E", 100);
      ctx.save();
      ctx.fillStyle = THEME.panel;
      roundRect(ctx, 50, 170, W - 100, 830, 36);
      ctx.fill();
      ctx.restore();
      const page = Math.max(0, Math.min(5, this.helpPage));
      const cardKinds = ["carrot", "apple", "corn"];
      const drawCard = (kind, x, y, w, dim = false) => {
        drawCardFace(ctx, x, y, w, w, kind, dim, this.assets);
      };
      const drawSlots = (y, filled, danger) => {
        const w = 66;
        const gap = 8;
        const total = 7 * w + 6 * gap;
        const x0 = (W - total) / 2;
        for (let i = 0; i < 7; i++) {
          const x = x0 + i * (w + gap);
          roundRect(ctx, x, y, w, w, 14);
          ctx.fillStyle = danger && i >= 5 ? "rgba(228,87,46,.28)" : "rgba(100,124,55,.20)";
          ctx.fill();
          ctx.strokeStyle = "rgba(251,255,221,.8)";
          ctx.lineWidth = 2;
          ctx.stroke();
          if (i < filled) drawCard(cardKinds[i % cardKinds.length], x + 4, y + 4, w - 8);
        }
      };
      const heading = (label) => text(ctx, label, W / 2, 236, 40, THEME.brown);
      const line = (label, y, size = 26) => text(ctx, label, W / 2, y, size, THEME.ink);
      if (page === 0) {
        heading("\u7B2C\u4E00\u6B65 \xB7 \u9009\u62E9\u9A6C\u724C");
        drawCard("carrot", 190, 330, 120);
        drawCard("apple", 340, 330, 120, true);
        drawCard("corn", 490, 330, 120);
        text(ctx, "\u88AB\u538B\u4F4F", 400, 480, 22, THEME.danger);
        text(ctx, "\u2191 \u8FD9\u5F20\u6682\u65F6\u4E0D\u80FD\u70B9", 400, 512, 22, "rgba(58,46,39,0.7)");
        line("\u53EA\u80FD\u70B9\u6CA1\u6709\u88AB\u4E0A\u5C42\u724C\u538B\u4F4F\u7684\u724C\u3002", 600);
        line("\u4EAE\u7740\u7684\u724C\u53EF\u4EE5\u70B9\uFF0C\u53D1\u6697\u7684\u724C\u4F1A\u88AB\u6321\u4F4F\u3002", 646, 24);
        line("\u70B9\u9519\u4E86\u53EA\u4F1A\u6447\u4E00\u4E0B\uFF0C\u4E0D\u4F1A\u6263\u5206\u3002", 700, 24);
      } else if (page === 1) {
        heading("\u7B2C\u4E8C\u6B65 \xB7 \u8FDB\u5165\u5361\u69FD");
        drawCard("apple", 315, 300, 110);
        text(ctx, "\u2193", W / 2, 470, 52, THEME.brown);
        drawSlots(520, 2, false);
        line("\u70B9\u4E2D\u7684\u724C\u4F1A\u98DE\u8FDB\u5E95\u90E8 7 \u683C\u5361\u69FD\u3002", 650);
        line("\u5361\u69FD\u6309\u70B9\u51FB\u987A\u5E8F\u6446\u653E\uFF0C\u5148\u770B\u6E05\u518D\u4E0B\u624B\u3002", 696, 24);
      } else if (page === 2) {
        heading("\u7B2C\u4E09\u6B65 \xB7 \u4E09\u724C\u6D88\u9664");
        drawCard("carrot", 150, 320, 100);
        drawCard("carrot", 265, 320, 100);
        drawCard("carrot", 380, 320, 100);
        text(ctx, "\uFF1D \u6D88\u9664\uFF01", 560, 380, 34, THEME.success);
        drawSlots(540, 0, false);
        line("\u4E09\u5F20\u76F8\u540C\u56FE\u6848\u8FDB\u5165\u5361\u69FD\u4F1A\u81EA\u52A8\u6D88\u9664\u3002", 680);
        line("\u4F18\u5148\u51D1\u4E09\u5F20\uFF0C\u4E0D\u8981\u4EC0\u4E48\u90FD\u5F80\u69FD\u91CC\u585E\u3002", 726, 24);
      } else if (page === 3) {
        heading("\u7B2C\u56DB\u6B65 \xB7 \u5931\u8D25\u6761\u4EF6");
        drawSlots(330, 7, true);
        text(ctx, "\u5361\u69FD\u6EE1 7 \u5F20\u4E14\u51D1\u4E0D\u6210\u4E09\u5F20 = \u5931\u8D25", W / 2, 500, 25, THEME.danger);
        line("\u5269 2 \u683C\u65F6\u4F1A\u63D0\u793A\uFF0C\u63D0\u524D\u7528\u9053\u5177\u3002", 600);
        line("\u5982\u679C\u6700\u540E\u4E00\u5F20\u6B63\u597D\u51D1\u6210\u4E09\u5F20\uFF0C\u5148\u6D88\u9664\uFF0C\u4E0D\u7B97\u5931\u8D25\u3002", 646, 23);
      } else if (page === 4) {
        heading("\u7B2C\u4E94\u6B65 \xB7 \u4E09\u79CD\u9053\u5177");
        const items = [
          { key: "undo", label: "\u64A4\u56DE", desc: "\u64A4\u9500\u4E0A\u4E00\u6B65\uFF0C\u8FDE\u6D88\u9664\u4E00\u8D77\u56DE\u9000" },
          { key: "stash", label: "\u79FB\u51FA", desc: "\u628A\u5361\u69FD\u6700\u65E9\u7684\u4E09\u5F20\u79FB\u5230\u4E34\u65F6\u533A" },
          { key: "shuffle", label: "\u6D17\u724C", desc: "\u91CD\u6392\u5269\u4F59\u724C\uFF0C\u56FE\u6848\u6570\u91CF\u4E0D\u53D8" }
        ];
        items.forEach((it, i) => {
          const y = 300 + i * 170;
          ctx.save();
          ctx.fillStyle = "rgba(255,247,232,0.9)";
          roundRect(ctx, 100, y, W - 200, 130, 24);
          ctx.fill();
          ctx.strokeStyle = "rgba(198,150,172,0.7)";
          ctx.lineWidth = 2;
          ctx.stroke();
          ctx.restore();
          text(ctx, it.label, 150, y + 52, 32, THEME.brown, "left");
          text(ctx, it.desc, 150, y + 96, 22, "rgba(58,46,39,0.75)", "left");
          text(ctx, `\u6BCF\u5C40\u81F3\u5C11 1 \u4E2A`, 620, y + 52, 18, "rgba(58,46,39,0.55)");
        });
        line("\u6BCF\u5C40\u521D\u59CB\u5171 5 \u4E2A\u9053\u5177\uFF0C\u81F3\u5C11\u6BCF\u79CD 1 \u4E2A\uFF0C\u5176\u4F59\u968F\u673A\u3002", 860, 23);
      } else {
        heading("\u7B2C\u516D\u6B65 \xB7 \u901A\u5173\u4E0E\u5956\u52B1");
        drawCard("corn", 170, 300, 100);
        drawCard("corn", 285, 300, 100);
        drawCard("corn", 400, 300, 100);
        const horse = drawHorse(ctx, this.assets, "king", W / 2, 620, 150);
        if (!horse) {
          ctx.fillStyle = THEME.gold;
          ctx.beginPath();
          ctx.arc(W / 2, 540, 60, 0, Math.PI * 2);
          ctx.fill();
          text(ctx, "\u2605", W / 2, 540, 58, "#7a4a12");
        }
        line("\u6E05\u7A7A\u5168\u90E8\u724C = \u901A\u5173\u3002", 700);
        line("\u7B2C\u4E8C\u5173\u6B63\u5E38\u901A\u5173 +1 \u53EA\u9A6C\uFF1B\u6559\u5B66\u5173\u4E0D\u53D1\u6B63\u5F0F\u5956\u52B1\u3002", 746, 23);
      }
      for (let i = 0; i < 6; i++) {
        ctx.beginPath();
        ctx.arc(W / 2 - 70 + i * 28, 960, 6, 0, Math.PI * 2);
        ctx.fillStyle = i === page ? "#E4572E" : "rgba(58,46,39,0.22)";
        ctx.fill();
      }
      if (page > 0) this.button(ctx, "helpPrev", { x: 80, y: 1010, w: 170, h: 80, label: "\u4E0A\u4E00\u9875" });
      this.button(ctx, "helpNext", { x: W - 250, y: 1010, w: 170, h: 80, label: page === 5 ? "\u5F00\u59CB\u6E38\u620F" : "\u4E0B\u4E00\u9875", primary: true });
      if (tutorial) this.button(ctx, "helpSkip", { x: (W - 220) / 2, y: 1110, w: 220, h: 70, label: "\u8DF3\u8FC7\u6559\u7A0B" });
      else this.button(ctx, "helpClose", { x: (W - 220) / 2, y: 1110, w: 220, h: 70, label: "\u8FD4\u56DE\u9996\u9875" });
    }
    posterData() {
      var _a;
      const r = (_a = this.lastResult) != null ? _a : { won: false, progress: 0, ms: 0 };
      return {
        dateKey: this.data.dateKey,
        progress: r.progress,
        ms: r.ms,
        bestProgress: this.data.level2BestProgress,
        attempts: this.data.attempts,
        won: r.won,
        line: r.won ? "\u4E07\u9A6C\u5954\u817E\uFF0C\u8E44\u58F0\u5982\u96F7" : pickFailLine(r.progress, this.data.attempts, 0)
      };
    }
    /** 生成海报 dataURL（测试与导出共用） */
    exportPoster() {
      const c = document.createElement("canvas");
      c.width = 750;
      c.height = 1334;
      const ctx = c.getContext("2d");
      if (!ctx) return "";
      drawPoster(ctx, 750, 1334, this.posterData(), this.assets);
      return c.toDataURL("image/png");
    }
    savePoster() {
      try {
        const url = this.exportPoster();
        if (!url) return;
        const a = document.createElement("a");
        a.href = url;
        a.download = "malege-" + this.data.dateKey + ".png";
        a.click();
        this.toast = { msg: "\u6D77\u62A5\u5DF2\u4FDD\u5B58", until: Date.now() + 1200 };
      } catch {
        this.toast = { msg: "\u5F53\u524D\u73AF\u5883\u4E0D\u652F\u6301\u4FDD\u5B58", until: Date.now() + 1200 };
      }
    }
    renderPoster(ctx) {
      drawPoster(ctx, W, H, this.posterData(), this.assets);
      this.button(ctx, "savePoster", { x: (W - 320) / 2, y: H - 160, w: 320, h: 96, label: "\u4FDD\u5B58\u56FE\u7247", primary: true });
      this.button(ctx, "backResult", { x: 30, y: H - 96, w: 160, h: 66, label: "\u8FD4\u56DE" });
    }
    renderResult(ctx, now) {
      var _a;
      const r = this.lastResult;
      if (!r) return;
      ctx.save();
      ctx.fillStyle = "rgba(20,16,12,0.22)";
      ctx.fillRect(0, 0, W, H);
      ctx.restore();
      const bob = Math.sin(now / 420) * 6;
      ctx.save();
      ctx.fillStyle = THEME.panel;
      roundRect(ctx, 60, 290, W - 120, 700, 40);
      ctx.fill();
      ctx.restore();
      drawHorse(ctx, this.assets, r.won ? "king" : "surprised", W / 2, 470 + bob, 160);
      text(ctx, r.won ? "\u901A\u5173\u6210\u529F" : "\u9A6C\u5931\u524D\u8E44", W / 2, 532 + bob, 54, r.won ? THEME.success : THEME.danger);
      text(ctx, `\u8FDB\u5EA6 ${r.progress}% \xB7 \u7528\u65F6 ${(r.ms / 1e3).toFixed(1)}s \xB7 \u5F97\u5206 ${r.score}`, W / 2, 588, 26, "rgba(58,46,39,0.78)");
      text(ctx, `\u6700\u9AD8\u8FDE\u51FB \xD7${Math.max(1, r.bestCombo)} \xB7 \u9A6C\u573A ${r.clears} \u5339`, W / 2, 626, 24, "rgba(58,46,39,0.6)");
      text(ctx, r.line, W / 2, 676, 28, "rgba(58,46,39,0.85)");
      const reward = r.reward;
      if (reward == null ? void 0 : reward.granted) {
        ctx.save();
        ctx.fillStyle = "rgba(242,177,52,0.18)";
        roundRect(ctx, 110, 706, W - 220, 92, 26);
        ctx.fill();
        ctx.strokeStyle = "rgba(242,177,52,0.9)";
        ctx.lineWidth = 3;
        ctx.stroke();
        ctx.restore();
        text(ctx, `\u83B7\u5F97 1 \u53EA\u9A6C \xB7 ${(_a = reward.horseName) != null ? _a : "\u7267\u573A\u65B0\u6210\u5458"}`, W / 2, 742, 26, THEME.brown);
        text(ctx, reward.isNewSpecies ? "\u65B0\u9A6C\u5339\u89E3\u9501\uFF01\u53BB\u56FE\u9274\u770B\u770B" : `\u9A6C\u573A\u73B0\u5728\u6709 ${reward.ranchCount} \u5339`, W / 2, 776, 21, "rgba(58,46,39,0.65)");
      } else if (r.won && this.levelIndex === 1) {
        text(ctx, "\u6559\u5B66\u5B8C\u6210\uFF0C\u51C6\u5907\u8FDB\u7267\u573A", W / 2, 742, 25, "rgba(58,46,39,0.6)");
        text(ctx, "\u6559\u5B66\u5173\u4E0D\u53D1\u6B63\u5F0F\u5956\u52B1\uFF0C\u7B2C\u4E8C\u5173\u901A\u5173 +1 \u53EA\u9A6C", W / 2, 776, 20, "rgba(58,46,39,0.55)");
      } else if (!r.won) {
        text(ctx, `\u4ECA\u65E5\u6700\u4F73\u8FDB\u5EA6 ${this.data.level2BestProgress}%`, W / 2, 742, 24, "rgba(58,46,39,0.6)");
      }
      this.button(ctx, r.won && this.levelIndex === 1 ? "next" : "again", {
        x: (W - 400) / 2,
        y: 820,
        w: 400,
        h: 92,
        label: r.won && this.levelIndex === 1 ? "\u8FDB\u5165\u7B2C\u4E8C\u5173" : "\u518D\u6765\u4E00\u5C40",
        primary: true
      });
      this.button(ctx, "share", { x: (W - 400) / 2, y: 930, w: 190, h: 74, label: "\u5206\u4EAB\u6210\u7EE9", icon: "share" });
      this.button(ctx, "home", { x: (W - 400) / 2 + 210, y: 930, w: 190, h: 74, label: "\u8FD4\u56DE\u9996\u9875", icon: "home" });
    }
    renderToast(ctx, now) {
      if (!this.toast || this.toast.until < now) return;
      const cy = this.screen === "help" ? 320 : 236;
      ctx.save();
      ctx.globalAlpha = 0.92;
      ctx.fillStyle = "rgba(58,46,39,0.82)";
      roundRect(ctx, W / 2 - 200, cy - 38, 400, 76, 38);
      ctx.fill();
      text(ctx, this.toast.msg, W / 2, cy, 30, "#FFF7E8");
      ctx.restore();
    }
  };

  // src/main.ts
  var boot = document.getElementById("boot");
  var bootMsg = document.getElementById("boot-msg");
  var bootRetry = document.getElementById("boot-retry");
  function fail(message) {
    if (boot) boot.hidden = false;
    if (bootMsg) bootMsg.textContent = message;
    if (bootRetry) bootRetry.hidden = false;
    document.documentElement.dataset.bootError = "1";
  }
  bootRetry == null ? void 0 : bootRetry.addEventListener("click", () => location.reload());
  globalThis.addEventListener("error", (event) => {
    fail("\u542F\u52A8\u51FA\u9519\uFF1A" + (event.message || "\u672A\u77E5\u9519\u8BEF") + "\u3002\u53EF\u4EE5\u70B9\u4E0B\u65B9\u6309\u94AE\u91CD\u8BD5\u3002");
  });
  globalThis.addEventListener("unhandledrejection", () => {
    fail("\u8D44\u6E90\u6216\u811A\u672C\u52A0\u8F7D\u5931\u8D25\u3002\u53EF\u4EE5\u70B9\u4E0B\u65B9\u6309\u94AE\u91CD\u8BD5\u3002");
  });
  var app = null;
  try {
    let activate2 = function(event, source) {
      if (event.cancelable) event.preventDefault();
      const p = toLogical(source.clientX, source.clientY);
      app == null ? void 0 : app.tapAt(p.x, p.y);
    };
    activate = activate2;
    const canvas = document.getElementById("game");
    if (!canvas) throw new Error("#game canvas not found");
    app = new MaApp(canvas);
    window.__ma = app;
    const toLogical = (clientX, clientY) => {
      const rect = canvas.getBoundingClientRect();
      const w = rect.width || 1;
      const h = rect.height || 1;
      return { x: (clientX - rect.left) / w * 750, y: (clientY - rect.top) / h * 1334 };
    };
    if ("PointerEvent" in window) {
      canvas.addEventListener("pointerdown", (event) => {
        if (event.isPrimary && event.button === 0) activate2(event, event);
      }, { passive: false });
    } else {
      let lastTouch = 0;
      canvas.addEventListener("touchstart", (event) => {
        const touch = event.changedTouches[0];
        if (touch && event.touches.length === 1) {
          lastTouch = Date.now();
          activate2(event, touch);
        }
      }, { passive: false });
      canvas.addEventListener("mousedown", (event) => {
        if (event.button === 0 && Date.now() - lastTouch > 700) activate2(event, event);
      });
    }
    globalThis.addEventListener("resize", () => app == null ? void 0 : app.resize());
    globalThis.addEventListener("orientationchange", () => {
      globalThis.setTimeout(() => app == null ? void 0 : app.resize(), 120);
      globalThis.setTimeout(() => app == null ? void 0 : app.resize(), 420);
    });
    if (typeof ResizeObserver !== "undefined") {
      try {
        new ResizeObserver(() => app == null ? void 0 : app.resize()).observe(canvas);
      } catch {
      }
    }
    const markReady = () => {
      if (window.__maReady) return;
      window.__maReady = true;
      document.documentElement.dataset.gameReady = "1";
      if (boot) boot.hidden = true;
      globalThis.dispatchEvent(new Event("malege:ready"));
    };
    app.resize();
    requestAnimationFrame(() => requestAnimationFrame(markReady));
    globalThis.setTimeout(markReady, 1200);
    globalThis.addEventListener("load", () => {
      app == null ? void 0 : app.resize();
      markReady();
    });
    Object.defineProperty(globalThis, "__maState", {
      get: () => app == null ? void 0 : app.getDebugState()
    });
  } catch (error) {
    fail("\u6E38\u620F\u521D\u59CB\u5316\u5931\u8D25\uFF1A" + (error instanceof Error ? error.message : String(error)));
  }
  var activate;
})();
