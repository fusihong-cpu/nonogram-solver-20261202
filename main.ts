import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2;
const rdPuz = (txt: string) => {
  const ls = txt.trim().split(/\r?\n/), [w, h] = ls[0]!.trim().split(/\s+/).map(Number) as [number, number];
  const cl = (l: string) => { const t = l.trim(); return !t || t === '0' ? [] : t.split(/\s+/).map(Number); };
  return { w, h, rows: ls.slice(1, 1 + h).map(cl), cols: ls.slice(1 + h, 1 + h + w).map(cl) };
};
const fmtG = (w: number, h: number, g: Int8Array) => {
  const o: string[] = [];
  for (let y = 0; y < h; y++) { let s = ''; for (let x = 0; x < w; x++) s += g[y * w + x] === F ? '#' : '.'; o.push(s); }
  return o.join('\n') + '\n';
};
const lc = (c: Int8Array) => {
  const o: number[] = []; let r = 0;
  for (let i = 0; i < c.length; i++) if (c[i] === F) r++; else if (r > 0) { o.push(r); r = 0; }
  if (r > 0) o.push(r);
  return o;
};
const eqC = (a: number[], b: number[]) => a.length === b.length && a.every((v, i) => v === b[i]);
const ver = (p: any, g: Int8Array) => {
  const { w: W, h: H, rows, cols } = p, col = new Int8Array(H);
  for (let y = 0; y < H; y++) if (!eqC(lc(g.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  for (let x = 0; x < W; x++) { for (let y = 0; y < H; y++) col[y] = g[y * W + x]!; if (!eqC(lc(col), cols[x])) return false; }
  return true;
};

class Cdcl {
  n: number; A: Int8Array; L: Int32Array; R: Int32Array; B: Int32Array; P: Int8Array; V: Float64Array;
  vB = 1; H: Int32Array; hp: Int32Array; hs: number; T: Int32Array; tl = 0; qh = 0; lim: number[] = [];
  C: (Int32Array | null)[] = []; il: number[] = []; lbd: number[] = []; ca: number[] = []; cB = 1;
  bin: number[][]; W: number[][]; un = false; sn: Uint8Array; ls: Uint8Array; cf = 0; bA = 0; bB = 0;
  constructor(n: number) {
    this.n = n; this.A = new Int8Array(n); this.L = new Int32Array(n);
    this.R = new Int32Array(n).fill(-1); this.B = new Int32Array(n).fill(-1);
    this.P = new Int8Array(n); this.V = new Float64Array(n);
    this.H = new Int32Array(n); this.hp = new Int32Array(n); this.hs = n;
    for (let i = 0; i < n; i++) { this.H[i] = i; this.hp[i] = i; }
    this.T = new Int32Array(n);
    this.bin = Array.from({ length: n * 2 }, () => []);
    this.W = Array.from({ length: n * 2 }, () => []);
    this.sn = new Uint8Array(n); this.ls = new Uint8Array(n + 5);
  }
  static id(x: number) { return x > 0 ? ((x - 1) << 1) : (((-x - 1) << 1) | 1); }
  sw(i: number, j: number) { const H = this.H, hp = this.hp, a = H[i]!, b = H[j]!; H[i] = b; H[j] = a; hp[b] = i; hp[a] = j; }
  up(i: number) { const H = this.H, V = this.V; while (i > 0) { const p = (i - 1) >> 1; if (V[H[i]!]! <= V[H[p]!]!) break; this.sw(i, p); i = p; } }
  dn(i: number) {
    const H = this.H, V = this.V, sz = this.hs;
    while (true) { let b = i, l = (i << 1) + 1, r = l + 1; if (l < sz && V[H[l]!]! > V[H[b]!]!) b = l; if (r < sz && V[H[r]!]! > V[H[b]!]!) b = r; if (b === i) break; this.sw(i, b); i = b; }
  }
  pop() { const t = this.H[0]!; this.hs--; if (this.hs > 0) { const l = this.H[this.hs]!; this.H[0] = l; this.hp[l] = 0; this.dn(0); } this.hp[t] = -1; return t; }
  ins(v: number) { if (this.hp[v] !== -1) return; const i = this.hs++; this.H[i] = v; this.hp[v] = i; this.up(i); }
  bump(v: number) {
    this.V[v] += this.vB;
    if (this.V[v]! > 1e100) { for (let i = 0; i < this.n; i++) this.V[i] *= 1e-100; this.vB *= 1e-100; }
    const p = this.hp[v]!; if (p !== -1) this.up(p);
  }
  val(id: number) { const a = this.A[id >> 1]!; return (id & 1) ? -a : a; }
  enq(id: number, fc: number, pt = -1) {
    const v = id >> 1, s = (id & 1) ? -1 : 1, c = this.A[v]!;
    if (c !== 0) return c === s;
    this.A[v] = s; this.L[v] = this.lim.length; this.R[v] = fc; this.B[v] = pt; this.P[v] = s > 0 ? 1 : 0; this.T[this.tl++] = id;
    return true;
  }
  addC(lits: number[]) {
    const sn = new Map<number, number>(), cl: number[] = [];
    for (let i = 0; i < lits.length; i++) {
      const id = Cdcl.id(lits[i]!), v = id >> 1, s = (id & 1) ? -1 : 1, c = this.A[v]!;
      if (c === s) return true; if (c === -s) continue;
      const pv = sn.get(v); if (pv === -s) return true;
      if (pv === undefined) { sn.set(v, s); cl.push(id); }
    }
    if (!cl.length) { this.un = true; return false; }
    if (cl.length === 1) { if (!this.enq(cl[0]!, -1)) { this.un = true; return false; } return true; }
    if (cl.length === 2) { const a = cl[0]!, b = cl[1]!; this.bin[a ^ 1]!.push(b); this.bin[b ^ 1]!.push(a); return true; }
    const ci = this.C.length, arr = Int32Array.from(cl);
    this.C.push(arr); this.il.push(0); this.lbd.push(0); this.ca.push(0);
    this.W[arr[0]! ^ 1]!.push(arr[1]!, ci); this.W[arr[1]! ^ 1]!.push(arr[0]!, ci);
    return true;
  }
  prop() {
    while (this.qh < this.tl) {
      const p = this.T[this.qh++]!, bl = this.bin[p]!;
      for (let i = 0; i < bl.length; i++) {
        const q = bl[i]!, qv = this.val(q);
        if (qv === -1) { this.bA = p ^ 1; this.bB = q; return -2; }
        if (qv === 0) this.enq(q, -2, p ^ 1);
      }
      const ws = this.W[p]!, len = ws.length, fl = p ^ 1; let i = 0, j = 0;
      while (i < len) {
        const blk = ws[i++]!, ci = ws[i++]!;
        if (this.val(blk) === 1) { ws[j++] = blk; ws[j++] = ci; continue; }
        const c = this.C[ci]; if (!c) continue;
        if (c[0] === fl) { c[0] = c[1]!; c[1] = fl; }
        const f = c[0]!, fv = this.val(f);
        if (fv === 1) { ws[j++] = f; ws[j++] = ci; continue; }
        let ok = false;
        for (let k = 2; k < c.length; k++) if (this.val(c[k]!) !== -1) { c[1] = c[k]!; c[k] = fl; this.W[c[1]! ^ 1]!.push(f, ci); ok = true; break; }
        if (ok) continue;
        ws[j++] = f; ws[j++] = ci;
        if (fv === -1) { while (i < len) { ws[j++] = ws[i++]!; ws[j++] = ws[i++]!; } ws.length = j; return ci; }
        this.enq(f, ci);
      }
      ws.length = j;
    }
    return -1;
  }
  bt(lvl: number) {
    if (this.lim.length <= lvl) return;
    const lm = this.lim[lvl]!;
    for (let i = this.tl - 1; i >= lm; i--) { const v = this.T[i]! >> 1; this.A[v] = 0; this.R[v] = -1; this.B[v] = -1; this.ins(v); }
    this.tl = lm; this.qh = lm; this.lim.length = lvl;
  }
  ana(ci: number) {
    const lr = [0], dl = this.lim.length, sn = this.sn, tc: number[] = [];
    let pC = 0, p = -1, idx = this.tl - 1, fi = true;
    do {
      if (ci === -2) {
        for (const q of (fi ? [this.bA, this.bB] : [this.B[p >> 1]!])) {
          const v = q >> 1, lv = this.L[v]!;
          if (!sn[v] && lv > 0) { this.bump(v); sn[v] = 1; tc.push(v); if (lv >= dl) pC++; else lr.push(q); }
        }
      } else {
        if (this.il[ci]) this.ca[ci] += this.cB;
        const c = this.C[ci]!;
        for (let j = fi ? 0 : 1; j < c.length; j++) {
          const q = c[j]!, v = q >> 1, lv = this.L[v]!;
          if (!sn[v] && lv > 0) { this.bump(v); sn[v] = 1; tc.push(v); if (lv >= dl) pC++; else lr.push(q); }
        }
      }
      fi = false; while (!sn[this.T[idx]! >> 1]) idx--;
      p = this.T[idx--]!; const pv = p >> 1; sn[pv] = 0; ci = this.R[pv]!; pC--;
    } while (pC > 0);
    lr[0] = p ^ 1;
    let w = 1;
    for (let i = 1; i < lr.length; i++) {
      const q = lr[i]!, v = q >> 1, ri = this.R[v]!; let rd = false;
      if (ri === -2) { const b = this.B[v]!; if (this.L[b >> 1] === 0 || sn[b >> 1]) rd = true; }
      else if (ri >= 0) { const rc = this.C[ri]!; rd = true; for (let k = 1; k < rc.length; k++) { const rv = rc[k]! >> 1; if (this.L[rv]! > 0 && !sn[rv]) { rd = false; break; } } }
      if (!rd) lr[w++] = q;
    }
    lr.length = w; for (const v of tc) sn[v] = 0;
    let btL = 0, mI = 1;
    for (let i = 1; i < lr.length; i++) { const lv = this.L[lr[i]! >> 1]!; if (lv > btL) { btL = lv; mI = i; } }
    if (lr.length > 1) { const t = lr[1]!; lr[1] = lr[mI]!; lr[mI] = t; }
    let g = 1; const ls = this.ls, td: number[] = [];
    for (let i = 1; i < lr.length; i++) { const lv = this.L[lr[i]! >> 1]!; if (!ls[lv]) { ls[lv] = 1; td.push(lv); g++; } }
    for (const lv of td) ls[lv] = 0;
    return { lr, btL, g };
  }
  red() {
    const lk = new Uint8Array(this.C.length);
    for (let i = 0; i < this.tl; i++) { const r = this.R[this.T[i]! >> 1]!; if (r >= 0) lk[r] = 1; }
    const cd: number[] = [];
    for (let i = 0; i < this.C.length; i++) if (this.il[i] && this.C[i] !== null && !lk[i] && this.lbd[i]! > 2) cd.push(i);
    cd.sort((a, b) => this.lbd[b]! - this.lbd[a]! || this.ca[a]! - this.ca[b]!);
    for (let i = 0; i < (cd.length >> 1); i++) this.C[cd[i]!] = null;
    for (let l = 0; l < this.W.length; l++) {
      const ws = this.W[l]!; let j = 0;
      for (let i = 0; i < ws.length; i += 2) if (this.C[ws[i + 1]!] !== null) { ws[j++] = ws[i]!; ws[j++] = ws[i + 1]!; }
      ws.length = j;
    }
  }
  solve(maxC: number) {
    if (this.un) return false;
    this.hs = 0;
    for (let v = 0; v < this.n; v++) if (this.A[v] === 0) { const i = this.hs++; this.H[i] = v; this.hp[v] = i; } else this.hp[v] = -1;
    for (let i = (this.hs >> 1) - 1; i >= 0; i--) this.dn(i);
    if (this.prop() !== -1) return false;
    const luby = (i: number) => { let s = 1, q = 0; while (s < i + 1) { q++; s = 2 * s + 1; } while (s - 1 !== i) { s = (s - 1) >> 1; q--; i %= s; } return 1 << q; };
    let rI = 0, nR = 64 * luby(0), cR = 0, lc = 0, mL = 15000;
    while (true) {
      const cf = this.prop();
      if (cf !== -1) {
        this.cf++; cR++;
        if (this.cf >= maxC) return null;
        if (!this.lim.length) return false;
        const { lr, btL, g } = this.ana(cf);
        this.bt(btL);
        if (lr.length === 1) this.enq(lr[0]!, -1);
        else if (lr.length === 2) { const a = lr[0]!, b = lr[1]!; this.bin[a ^ 1]!.push(b); this.bin[b ^ 1]!.push(a); this.enq(a, -2, b); }
        else {
          const ci = this.C.length, arr = Int32Array.from(lr);
          this.C.push(arr); this.il.push(1); this.lbd.push(g); this.ca.push(this.cB);
          this.W[arr[0]! ^ 1]!.push(arr[1]!, ci); this.W[arr[1]! ^ 1]!.push(arr[0]!, ci);
          this.enq(arr[0]!, ci); lc++;
        }
        this.vB /= 0.95; this.cB /= 0.999;
        if (lc >= mL) { this.red(); lc = 0; mL = Math.min(80000, Math.floor(mL * 1.15)); }
      } else {
        if (cR >= nR) { this.bt(0); cR = 0; nR = 64 * luby(++rI); continue; }
        let v = -1; while (this.hs > 0) { const x = this.pop(); if (this.A[x] === 0) { v = x; break; } }
        if (v === -1) return true;
        this.lim.push(this.tl); this.enq((v << 1) | (this.P[v] ? 0 : 1), -1);
      }
    }
  }
}

class Eng {
  p: any; W: number; H: number; rows: number[][]; cols: number[][]; N: number;
  eb: Int32Array; fb: Int32Array; e: Int32Array; l: Int32Array;
  iF: Uint8Array; iB: Uint8Array; cE: Uint8Array; fM: Int32Array; lb: Int8Array; lo: Int8Array;
  w0: Float64Array; w1: Float64Array; z1: Int32Array; p1: Float64Array; ip1: Float64Array;
  fF: Float64Array; fB: Float64Array; df: Float64Array; ip: Float64Array; op: Float64Array;
  dR: Uint8Array; dC: Uint8Array;
  constructor(p: any) {
    this.p = p; this.W = p.w; this.H = p.h; this.rows = p.rows; this.cols = p.cols; this.N = this.W * this.H;
    const mL = Math.max(this.W, this.H), mK = Math.max(...this.rows.map((r: any) => r.length), ...this.cols.map((c: any) => c.length), 1);
    this.eb = new Int32Array(mL + 1); this.fb = new Int32Array(mL + 1); this.e = new Int32Array(mK); this.l = new Int32Array(mK);
    this.iF = new Uint8Array((mK + 1) * (mL + 1)); this.iB = new Uint8Array((mK + 1) * (mL + 2));
    this.cE = new Uint8Array(mL); this.fM = new Int32Array(mL + 1); this.lb = new Int8Array(mL); this.lo = new Int8Array(mL);
    this.w0 = new Float64Array(mL); this.w1 = new Float64Array(mL); this.z1 = new Int32Array(mL + 1);
    this.p1 = new Float64Array(mL + 1); this.ip1 = new Float64Array(mL + 1);
    this.fF = new Float64Array((mK + 1) * (mL + 1)); this.fB = new Float64Array((mK + 1) * (mL + 2));
    this.df = new Float64Array(mL + 1); this.ip = new Float64Array(mL); this.op = new Float64Array(mL);
    this.dR = new Uint8Array(this.H); this.dC = new Uint8Array(this.W);
  }
  sLine(ln: Int8Array, L: number, cl: number[], out: Int8Array) {
    const k = cl.length;
    if (!k) { for (let i = 0; i < L; i++) { if (ln[i] === F) return false; out[i] = E; } return true; }
    const eb = this.eb, fb = this.fb, e = this.e, l = this.l; eb[0] = 0; fb[0] = 0;
    for (let i = 0; i < L; i++) { eb[i + 1] = eb[i]! + (ln[i] === E ? 1 : 0); fb[i + 1] = fb[i]! + (ln[i] === F ? 1 : 0); }
    let pos = 0;
    for (let j = 0; j < k; j++) { const len = cl[j]!; while (pos + len <= L && eb[pos + len]! - eb[pos]! !== 0) pos++; e[j] = pos; pos += len + 1; }
    pos = L;
    for (let j = k - 1; j >= 0; j--) { const len = cl[j]!; pos -= len; while (pos >= 0 && eb[pos + len]! - eb[pos]! !== 0) pos--; l[j] = pos; pos--; }
    for (let j = 0; j < k; j++) if (e[j]! > l[j]!) return false;
    const W1 = L + 1, Fw = this.iF; Fw.fill(0, 0, (k + 1) * W1);
    for (let i = 0; i <= L; i++) if (fb[i] === 0) Fw[i] = 1; else break;
    for (let j = 1; j <= k; j++) {
      const len = cl[j - 1]!, rO = j * W1, pO = (j - 1) * W1;
      for (let i = e[j - 1]! + len; i <= L; i++) {
        let ok = Fw[rO + i - 1] === 1 && ln[i - 1] !== F;
        if (!ok) { const s = i - len; if (s >= e[j - 1]! && eb[i]! - eb[s]! === 0) ok = j === 1 ? Fw[s] === 1 : (s >= 1 && ln[s - 1] !== F && Fw[pO + s - 1] === 1); }
        if (ok) Fw[rO + i] = 1;
      }
    }
    if (Fw[k * W1 + L] !== 1) return false;
    const W2 = L + 2, Bw = this.iB, bO = k * W2; Bw.fill(0, 0, (k + 1) * W2);
    for (let i = L; i >= 0; i--) if (fb[L]! - fb[i]! === 0) Bw[bO + i] = 1; else break;
    for (let j = k - 1; j >= 0; j--) {
      const len = cl[j]!, rO = j * W2, nO = (j + 1) * W2;
      for (let i = l[j]!; i >= 0; i--) {
        let ok = ln[i] !== F && Bw[rO + i + 1] === 1;
        if (!ok) { const end = i + len; if (end <= L && eb[end]! - eb[i]! === 0) ok = j === k - 1 ? Bw[bO + end] === 1 : (end < L && ln[end] !== F && Bw[nO + end + 1] === 1); }
        if (ok) Bw[rO + i] = 1;
      }
    }
    const cE = this.cE, fM = this.fM; cE.fill(0, 0, L); fM.fill(0, 0, L + 1);
    for (let c = 0; c < L; c++) { if (ln[c] === F) continue; for (let j = 0; j <= k; j++) if (Fw[j * W1 + c] === 1 && Bw[j * W2 + c + 1] === 1) { cE[c] = 1; break; } }
    for (let j = 0; j < k; j++) {
      const len = cl[j]!, rO = j * W1, nO = (j + 1) * W2, sM = l[j]!;
      for (let s = e[j]!; s <= sM; s++) {
        const end = s + len; if (eb[end]! - eb[s]! !== 0) continue;
        if (!(j === 0 ? Fw[s] === 1 : (s >= 1 && ln[s - 1] !== F && Fw[rO + s - 1] === 1))) continue;
        if (!(j === k - 1 ? Bw[bO + end] === 1 : (end < L && ln[end] !== F && Bw[nO + end + 1] === 1))) continue;
        fM[s]++; fM[end]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) { run += fM[c]!; const f = run > 0, em = cE[c] === 1; if (!f && !em) return false; out[c] = f && em ? U : f ? F : E; }
    return true;
  }
  ls(g: Int8Array) {
    const { W, H, rows, cols, lb, lo } = this, dr = this.dR.fill(1), dc = this.dC.fill(1);
    let more = true;
    while (more) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!dr[y]) continue; dr[y] = 0; const off = y * W; let uk = 0;
        for (let x = 0; x < W; x++) { const v = g[off + x]!; lb[x] = v; if (!v) uk++; }
        if (!uk) continue;
        if (!this.sLine(lb, W, rows[y]!, lo)) return -1;
        for (let x = 0; x < W; x++) if (lo[x] !== lb[x]) { g[off + x] = lo[x]!; dc[x] = 1; more = true; }
      }
      for (let x = 0; x < W; x++) {
        if (!dc[x]) continue; dc[x] = 0; let uk = 0;
        for (let y = 0; y < H; y++) { const v = g[y * W + x]!; lb[y] = v; if (!v) uk++; }
        if (!uk) continue;
        if (!this.sLine(lb, H, cols[x]!, lo)) return -1;
        for (let y = 0; y < H; y++) if (lo[y] !== lb[y]) { g[y * W + x] = lo[y]!; dr[y] = 1; more = true; }
      }
    }
    for (let i = 0; i < this.N; i++) if (!g[i]) return 0;
    return ver(this.p, g) ? 1 : -1;
  }
  lMarg(ln: Int8Array, L: number, cl: number[], pin: Float64Array, op: Float64Array, eps = 1e-4) {
    const k = cl.length;
    if (!k) { for (let i = 0; i < L; i++) { if (ln[i] === F) return false; op[i] = 0; } return true; }
    const w0 = this.w0, w1 = this.w1, z1 = this.z1, p1 = this.p1, ip1 = this.ip1, hi = 1 - eps;
    z1[0] = 0; p1[0] = 1; ip1[0] = 1;
    for (let i = 0; i < L; i++) {
      const v = ln[i]; let a0: number, a1: number;
      if (v === F) { a1 = 2; a0 = 0; } else if (v === E) { a1 = 0; a0 = 2; }
      else { const q = pin[i]! < eps ? eps : (pin[i]! > hi ? hi : pin[i]!); a1 = 2 * q; a0 = 2 * (1 - q); }
      w0[i] = a0; w1[i] = a1;
      if (a1 === 0) { z1[i + 1] = z1[i]! + 1; p1[i + 1] = p1[i]!; ip1[i + 1] = ip1[i]!; }
      else { z1[i + 1] = z1[i]!; const pr = p1[i]! * a1; p1[i + 1] = pr; ip1[i + 1] = 1 / pr; }
    }
    const e = this.e, l = this.l; let pos = 0;
    for (let j = 0; j < k; j++) { const len = cl[j]!; while (pos + len <= L && z1[pos + len]! - z1[pos]! !== 0) pos++; e[j] = pos; pos += len + 1; }
    pos = L;
    for (let j = k - 1; j >= 0; j--) { const len = cl[j]!; pos -= len; while (pos >= 0 && z1[pos + len]! - z1[pos]! !== 0) pos--; l[j] = pos; pos--; }
    for (let j = 0; j < k; j++) if (e[j]! > l[j]!) return false;
    const W1 = L + 1, Fw = this.fF; Fw.fill(0, 0, (k + 1) * W1); Fw[0] = 1;
    for (let i = 1; i <= L; i++) { const f = Fw[i - 1]! * w0[i - 1]!; if (!f) break; Fw[i] = f; }
    for (let j = 1; j <= k; j++) {
      const len = cl[j - 1]!, rO = j * W1, pO = (j - 1) * W1, ej = e[j - 1]!, lj = l[j - 1]!;
      for (let i = ej + len; i <= L; i++) {
        let val = Fw[rO + i - 1]! * w0[i - 1]!; const s = i - len;
        if (s <= lj && z1[i] === z1[s]) { const fs = j === 1 ? Fw[s]! : (s >= 1 ? Fw[pO + s - 1]! * w0[s - 1]! : 0); if (fs > 0) val += fs * (p1[i]! * ip1[s]!); }
        Fw[rO + i] = val;
      }
    }
    const Z = Fw[k * W1 + L]!; if (!(Z > 0) || !Number.isFinite(Z)) return false;
    const W2 = L + 2, Bw = this.fB, bO = k * W2; Bw.fill(0, 0, (k + 1) * W2); Bw[bO + L] = 1;
    for (let i = L - 1; i >= 0; i--) { const b = Bw[bO + i + 1]! * w0[i]!; if (!b) break; Bw[bO + i] = b; }
    for (let j = k - 1; j >= 0; j--) {
      const len = cl[j]!, rO = j * W2, nO = (j + 1) * W2, ej = e[j]!, lj = l[j]!;
      for (let i = lj; i >= 0; i--) {
        let val = Bw[rO + i + 1]! * w0[i]!;
        if (i >= ej) {
          const end = i + len;
          if (z1[end] === z1[i]) { const bs = j === k - 1 ? Bw[bO + end]! : (end < L ? Bw[nO + end + 1]! * w0[end]! : 0); if (bs > 0) val += bs * (p1[end]! * ip1[i]!); }
        }
        Bw[rO + i] = val;
      }
    }
    const df = this.df, iZ = 1 / Z; df.fill(0, 0, L + 1);
    for (let j = 0; j < k; j++) {
      const len = cl[j]!, s0 = e[j]!, s1 = l[j]!, rO = j * W1, nO = (j + 1) * W2;
      for (let s = s0; s <= s1; s++) {
        const end = s + len; if (z1[end] !== z1[s]) continue;
        const lf = j === 0 ? Fw[s]! : (s >= 1 ? Fw[rO + s - 1]! * w0[s - 1]! : 0); if (!lf) continue;
        const rt = j === k - 1 ? Bw[bO + end]! : (end < L ? Bw[nO + end + 1]! * w0[end]! : 0); if (!rt) continue;
        const w = lf * rt * (p1[end]! * ip1[s]!) * iZ; df[s] += w; df[end] -= w;
      }
    }
    let acc = 0;
    for (let c = 0; c < L; c++) {
      acc += df[c]!;
      if (ln[c] === F) { op[c] = 1; continue; } if (ln[c] === E) { op[c] = 0; continue; }
      let sE = 0; for (let j = 0; j <= k; j++) sE += Fw[j * W1 + c]! * Bw[j * W2 + c + 1]!;
      const eF = (acc > 0 ? acc : 0) / w1[c]!, eE = sE * iZ, tot = eF + eE;
      op[c] = tot > 0 ? eF / tot : 0.5;
    }
    return true;
  }
  bp(g: Int8Array, it: number, r2c: Float64Array, c2r: Float64Array, d = 0.5, eps = 1e-4) {
    const { W, H, rows, cols, N, lb, ip, op } = this;
    for (let t = 0; t < it; t++) {
      for (let y = 0; y < H; y++) {
        const o = y * W; let uk = 0;
        for (let x = 0; x < W; x++) { const v = g[o + x]!; lb[x] = v; if (!v) uk++; ip[x] = c2r[o + x]!; }
        if (!uk) continue;
        if (!this.lMarg(lb, W, rows[y]!, ip, op, eps)) return null;
        for (let x = 0; x < W; x++) r2c[o + x] = d * op[x]! + (1 - d) * r2c[o + x]!;
      }
      for (let x = 0; x < W; x++) {
        let uk = 0;
        for (let y = 0; y < H; y++) { const v = g[y * W + x]!; lb[y] = v; if (!v) uk++; ip[y] = r2c[y * W + x]!; }
        if (!uk) continue;
        if (!this.lMarg(lb, H, cols[x]!, ip, op, eps)) return null;
        for (let y = 0; y < H; y++) c2r[y * W + x] = d * op[y]! + (1 - d) * c2r[y * W + x]!;
      }
    }
    const bl = new Float64Array(N);
    for (let i = 0; i < N; i++) {
      if (g[i] === F) bl[i] = 1; else if (g[i] === E) bl[i] = 0;
      else { const a = r2c[i]! * c2r[i]!, b = (1 - r2c[i]!) * (1 - c2r[i]!); bl[i] = a + b > 0 ? a / (a + b) : 0.5; }
    }
    return bl;
  }
}

function runSat(p: any, g: Int8Array, bl: Float64Array | null, maxC: number, aS = 12) {
  if (maxC <= 0) return { st: 0, cf: 0, g: null as Int8Array | null };
  const { w: W, h: H, rows, cols } = p, cls: number[][] = [], vP: number[] = [], vA: number[] = [];
  let nV = W * H + 1;
  for (let i = 0; i < W * H; i++) {
    if (g[i] === F) cls.push([i + 1]); else if (g[i] === E) cls.push([-(i + 1)]);
    const b = bl ? bl[i]! : 0.5; vP.push(b >= 0.5 ? 1 : 0); vA.push(aS * Math.abs(b - 0.5));
  }
  const enc = (L: number, cl: number[], cV: (c: number) => number, cB: (c: number) => number) => {
    const k = cl.length; if (!k) { for (let c = 0; c < L; c++) cls.push([-cV(c)]); return; }
    const e = new Int32Array(k), l = new Int32Array(k); let pos = 0;
    for (let j = 0; j < k; j++) { e[j] = pos; pos += cl[j]! + 1; }
    pos = L; for (let j = k - 1; j >= 0; j--) { pos -= cl[j]!; l[j] = pos; pos--; }
    const tCS = cl.reduce((a, b) => a + b, 0), cBl = new Float64Array(L + 1);
    for (let c = 0; c < L; c++) cBl[c + 1] = cBl[c]! + cB(c);
    const tB = Math.max(1e-6, cBl[L]!), P = Array.from({ length: k }, () => new Map<number, number>());
    let prC = 0;
    for (let j = 0; j < k; j++) {
      const tF = (prC + 0.5) * (tB / Math.max(1, tCS)); let est = Math.round((e[j]! + l[j]!) * 0.5);
      for (let c = e[j]!; c <= l[j]!; c++) if (cBl[c]! >= tF) { est = c; break; }
      est = Math.max(e[j]!, Math.min(l[j]!, est));
      for (let s = e[j]!; s < l[j]!; s++) { const v = nV++; P[j]!.set(s, v); vA[v - 1] = 0.01; vP[v - 1] = s >= est ? 1 : 0; }
      prC += cl[j]!;
    }
    const gP = (j: number, s: number) => s < e[j]! ? 0 : s >= l[j]! ? 1 : P[j]!.get(s)!;
    for (let j = 0; j < k; j++) for (let s = e[j]!; s < l[j]! - 1; s++) cls.push([-P[j]!.get(s)!, P[j]!.get(s + 1)!]);
    for (let j = 0; j < k - 1; j++) {
      const d = cl[j]! + 1;
      for (let s = e[j]!; s <= l[j]!; s++) {
        const pn = gP(j + 1, s + d), pc = gP(j, s);
        if (pn === 0 || pc === 1) continue;
        if (pn === 1) cls.push([pc]); else if (pc === 0) cls.push([-pn]); else cls.push([-pn, pc]);
      }
    }
    const cov: number[][] = Array.from({ length: L }, () => []);
    for (let j = 0; j < k; j++) {
      const bL = cl[j]!;
      for (let c = e[j]!; c <= l[j]! + bL - 1; c++) {
        const ph = gP(j, c), pl = gP(j, c - bL);
        if (ph === 0 || pl === 1) continue;
        if (ph === 1 && pl === 0) { cls.push([cV(c)]); cov[c]!.push(-1); continue; }
        if (ph === 1) { cls.push([pl, cV(c)]); cov[c]!.push(-pl); }
        else if (pl === 0) { cls.push([-ph, cV(c)]); cov[c]!.push(ph); }
        else {
          const bV = nV++; vA[bV - 1] = 0.005; vP[bV - 1] = cB(c) >= 0.5 ? 1 : 0;
          cls.push([-bV, ph], [-bV, -pl], [-ph, pl, bV], [-bV, cV(c)]); cov[c]!.push(bV);
        }
      }
    }
    for (let c = 0; c < L; c++) { const cv = cov[c]!; if (cv.includes(-1)) continue; cls.push(cv.length ? [-cV(c), ...cv] : [-cV(c)]); }
  };
  for (let y = 0; y < H; y++) enc(W, rows[y], x => y * W + x + 1, x => bl ? bl[y * W + x]! : 0.5);
  for (let x = 0; x < W; x++) enc(H, cols[x], y => y * W + x + 1, y => bl ? bl[y * W + x]! : 0.5);
  const sat = new Cdcl(nV - 1);
  for (let v = 0; v < sat.n; v++) { sat.P[v] = vP[v] || 0; sat.V[v] = vA[v] || 0; }
  for (const cl of cls) if (!sat.addC(cl)) break;
  const res = sat.solve(maxC);
  if (res === true) { const out = new Int8Array(W * H); for (let i = 0; i < out.length; i++) out[i] = sat.A[i]! > 0 ? F : E; return { st: 1, cf: sat.cf, g: out }; }
  return { st: res === false ? -1 : 0, cf: sat.cf, g: null as Int8Array | null };
}

type CP = { g: Int8Array; b: Float64Array };
function decim(eng: Eng, g0: Int8Array, o: number[], br: { left: number }) {
  const [d, mS, iI, sI, pT, mBC, mBF, fBC, fBF, sC] = o as [number, number, number, number, number, number, number, number, number, number];
  const N = eng.N, r2c = new Float64Array(N).fill(0.5), c2r = new Float64Array(N).fill(0.5), cps: CP[] = [];
  let cur = g0.slice();
  for (let s = 0; s < mS; s++) {
    const bl = eng.bp(cur, s ? sI : iI, r2c, c2r, d, 1e-4);
    if (!bl) break;
    const cd = new Int8Array(N); for (let i = 0; i < N; i++) cd[i] = bl[i]! >= 0.5 ? F : E;
    if (ver(eng.p, cd)) return { ok: true, g: cd, cps };
    cps.push({ g: cur.slice(), b: bl });
    const uks: { i: number; p: number; pol: number }[] = [];
    for (let i = 0; i < N; i++) if (!cur[i]) uks.push({ i, p: bl[i]!, pol: Math.abs(bl[i]! - 0.5) });
    if (!uks.length) break;
    uks.sort((a, b) => b.pol - a.pol);
    if (uks.length <= sC) {
      const sr = runSat(eng.p, cur, bl, Math.min(2000, br.left), 12);
      br.left -= sr.cf;
      if (sr.st === 1) return { ok: true, g: sr.g!, cps };
      break;
    }
    let bS = 0; const mB = Math.max(1, Math.min(mBC, Math.floor(uks.length * mBF)));
    while (bS < mB && uks[bS]!.pol >= pT) bS++;
    if (!bS) bS = Math.max(1, Math.min(fBC, Math.floor(uks.length * fBF)));
    let ok = false;
    while (bS >= 1) {
      const nx = cur.slice(); for (let k = 0; k < bS; k++) nx[uks[k]!.i] = uks[k]!.p >= 0.5 ? F : E;
      const st = eng.ls(nx);
      if (st === 1) return { ok: true, g: nx, cps };
      if (st === 0) { cur = nx; ok = true; break; }
      bS = Math.floor(bS / 2);
    }
    if (!ok) break;
  }
  return { ok: false, g: null as Int8Array | null, cps };
}

function cpSat(p: any, cps: CP[], fr: number[], mC: number, br: { left: number }) {
  if (!cps.length || br.left <= 0) return null;
  const idxs = [...new Set(fr.map(f => f === 1 ? cps.length - 1 : Math.floor(cps.length * f)))].sort((a, b) => b - a);
  for (const ix of idxs) {
    if (br.left <= 0) break;
    const cp = cps[ix]!, sr = runSat(p, cp.g, cp.b, Math.min(mC, br.left), 12);
    br.left -= sr.cf; if (sr.st === 1) return sr.g;
  }
  return null;
}

function solvePuz(p: any, bgt: number) {
  const eng = new Eng(p), g0 = new Int8Array(eng.N);
  if (eng.ls(g0) === 1) return { g: g0, uC: 0 };
  const br = { left: bgt };
  const r1 = decim(eng, g0, [0.5, 26, 22, 7, 0.492, 65, 0.11, 10, 0.03, 350], br);
  if (r1.ok) return { g: r1.g!, uC: bgt - br.left };
  const c1 = cpSat(p, r1.cps, [1, 0.6, 0.3], 500, br);
  if (c1) return { g: c1, uC: bgt - br.left };
  const r2 = decim(eng, g0, [0.28, 45, 26, 7, 0.495, 40, 0.09, 8, 0.025, 350], br);
  if (r2.ok) return { g: r2.g!, uC: bgt - br.left };
  const c2 = cpSat(p, r2.cps, [1, 0.5], 500, br);
  if (c2) return { g: c2, uC: bgt - br.left };
  const r3 = decim(eng, g0, [0.35, 140, 28, 5, 0.498, 12, 0.035, 3, 0.01, 400], br);
  if (r3.ok) return { g: r3.g!, uC: bgt - br.left };
  const c3 = cpSat(p, r3.cps, [1, 0.7], 450, br);
  if (c3) return { g: c3, uC: bgt - br.left };
  const rb = (r2.cps[0] || r1.cps[0] || r3.cps[0])?.b;
  if (rb && br.left > 0) {
    const sr = runSat(p, g0, rb, Math.min(1000, br.left), 12);
    br.left -= sr.cf; if (sr.st === 1) return { g: sr.g!, uC: bgt - br.left };
  }
  return { g: g0, uC: bgt - br.left };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input', O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
let left = 12000;
for (let i = 0; i < ids.length; i++) {
  const id = ids[i]!, p = rdPuz(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const alloc = Math.min(2600, Math.floor(left / (ids.length - i))), res = solvePuz(p, alloc);
  left -= res.uC;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), fmtG(p.w, p.h, res.g));
}
