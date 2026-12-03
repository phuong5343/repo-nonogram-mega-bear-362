// Nonogram solver: exact DP line solver + queue propagation + failed-literal
// probing (contradiction forcing, surviving-trial adoption, and the
// consensus of both trials) + deterministic DFS with probing at near-solved
// nodes. Deterministic: work is counted in solver steps only (no wall clock,
// no randomness, no env reads in the solver), so output is identical across
// runs. Written fresh for mega-bear-362, nonogram-solver-01-run-20261202.
import { mkdirSync, readdirSync, readFileSync, writeFileSync, existsSync } from 'node:fs';
import { join } from 'node:path';

// ---------- deterministic work budget (step-counted) ----------
let steps = 0; // per puzzle
let totalSteps = 0; // across the whole run
let budget = 0;
let totalBudget = 0;
function over() { return steps > budget || totalSteps > totalBudget; }

// ---------- scratch buffers for the line solver ----------
const MAXN = 128;
const MAXB = 128;
const W1 = MAXN + 1;
const fB = new Uint8Array((MAXB + 1) * W1);
const hB = new Uint8Array((MAXB + 1) * W1);
const ceB = new Uint8Array(MAXN);
const fpB = new Int32Array(MAXN + 1);
const ffB = new Int32Array(MAXN + 1); // prefix sums of known-filled cells
const lineB = new Int8Array(MAXN);
const forcedB = new Int8Array(MAXN);

// Solve one line exactly with forward/backward DP over block placements.
// clues: block lengths (empty array = all empty). known: length n, -1 unknown,
// 0 empty, 1 filled. forcedB gets forced values (-1 = not forced).
// Returns -1 on contradiction, 0 no change, 1 changed.
function solveLine(clues, known, n) {
  const B = clues.length;
  for (let c = 0; c < n; c++) ceB[c] = known[c] !== 1 ? 1 : 0;
  fpB[0] = 0;
  ffB[0] = 0;
  for (let c = 0; c < n; c++) {
    fpB[c + 1] = fpB[c] + (known[c] === 0 ? 1 : 0);
    ffB[c + 1] = ffB[c] + (known[c] === 1 ? 1 : 0);
  }
  // forward: f[i][j] = first i blocks fit in cells [0, j)
  fB[0] = 1;
  for (let j = 1; j <= n; j++) fB[j] = (fB[j - 1] && ceB[j - 1]) ? 1 : 0;
  for (let i = 1; i <= B; i++) {
    const L = clues[i - 1];
    const base = i * W1, pbase = (i - 1) * W1;
    fB[base] = 0;
    for (let j = 1; j <= n; j++) {
      let v = (ceB[j - 1] && fB[base + j - 1]) ? 1 : 0;
      if (!v && j >= L && fpB[j] - fpB[j - L] === 0) {
        if (j - L === 0) v = fB[pbase] ? 1 : 0;
        else if (ceB[j - L - 1] && fB[pbase + j - L - 1]) v = 1;
      }
      fB[base + j] = v;
    }
  }
  if (!fB[B * W1 + n]) return -1;
  // backward: h[i][j] = blocks i.. fit in cells [j, n). With no blocks left
  // the tail must hold no known-filled cell.
  for (let j = 0; j <= n; j++) hB[B * W1 + j] = (ffB[n] - ffB[j] === 0) ? 1 : 0;
  for (let i = B - 1; i >= 0; i--) {
    const L = clues[i];
    const base = i * W1, nbase = (i + 1) * W1;
    hB[base + n] = 0;
    for (let j = n - 1; j >= 0; j--) {
      let v = (ceB[j] && hB[base + j + 1]) ? 1 : 0;
      if (!v && j + L <= n && fpB[j + L] - fpB[j] === 0) {
        if (j + L === n) v = (i + 1 === B) ? 1 : 0;
        else if (ceB[j + L] && hB[nbase + j + L + 1]) v = 1;
      }
      hB[base + j] = v;
    }
  }
  let changed = 0;
  for (let c = 0; c < n; c++) {
    forcedB[c] = -1;
    let possE = 0;
    if (ceB[c]) {
      for (let i = 0; i <= B; i++) {
        if (fB[i * W1 + c] && hB[i * W1 + c + 1]) { possE = 1; break; }
      }
    }
    let possF = 0;
    if (known[c] !== 0) {
      for (let i = 0; i < B && !possF; i++) {
        const L = clues[i];
        const sMin = Math.max(0, c - L + 1);
        const sMax = Math.min(c, n - L);
        for (let s = sMin; s <= sMax; s++) {
          const pre = s === 0 ? (i === 0) : (ceB[s - 1] && fB[i * W1 + s - 1]);
          if (!pre) continue;
          if (fpB[s + L] - fpB[s] !== 0) continue;
          const suf = (s + L === n) ? (i + 1 === B) : (ceB[s + L] && hB[(i + 1) * W1 + s + L + 1]);
          if (suf) { possF = 1; break; }
        }
      }
    }
    if (!possE && !possF) return -1;
    if (known[c] === -1) {
      if (!possE) { forcedB[c] = 1; changed = 1; }
      else if (!possF) { forcedB[c] = 0; changed = 1; }
    }
  }
  return changed;
}

// Propagate line solutions to a fixpoint. Line ids: 0..H-1 rows, H..H+W-1 cols.
// seeds: null = all lines, else the lines to start from. Returns 1 ok,
// 0 contradiction, -1 budget exhausted.
function propagate(grid, W, H, rowClues, colClues, seeds) {
  const total = H + W;
  const inQ = new Uint8Array(total);
  const q = [];
  const push = (id) => { if (!inQ[id]) { inQ[id] = 1; q.push(id); } };
  if (seeds) for (const id of seeds) push(id);
  else for (let id = 0; id < total; id++) push(id);
  let qh = 0;
  while (qh < q.length) {
    if (over()) return -1;
    const id = q[qh++];
    inQ[id] = 0;
    if (id < H) {
      const r = id;
      for (let c = 0; c < W; c++) lineB[c] = grid[r * W + c];
      steps++; totalSteps++;
      const res = solveLine(rowClues[r], lineB, W);
      if (res === -1) return 0;
      if (res === 1) {
        for (let c = 0; c < W; c++) {
          if (forcedB[c] !== -1) { grid[r * W + c] = forcedB[c]; push(H + c); }
        }
      }
    } else {
      const c = id - H;
      for (let r = 0; r < H; r++) lineB[r] = grid[r * W + c];
      steps++; totalSteps++;
      const res = solveLine(colClues[c], lineB, H);
      if (res === -1) return 0;
      if (res === 1) {
        for (let r = 0; r < H; r++) {
          if (forcedB[r] !== -1) { grid[r * W + c] = forcedB[r]; push(r); }
        }
      }
    }
  }
  return 1;
}

// Copy src's known cells into grid where grid is unknown; return the seed
// line ids (rows/cols that gained a cell) for a follow-up propagate.
function adopt(grid, src, W, H) {
  const seeds = [];
  const seen = new Uint8Array(H + W);
  for (let i = 0; i < W * H; i++) {
    if (grid[i] === -1 && src[i] !== -1) {
      grid[i] = src[i];
      const r = (i / W) | 0, c = i % W;
      if (!seen[r]) { seen[r] = 1; seeds.push(r); }
      if (!seen[H + c]) { seen[H + c] = 1; seeds.push(H + c); }
    }
  }
  return seeds;
}

// Failed-literal probing: for unknown cells in row-major order (bounded per
// round), try the cell filled then empty and propagate each way. If one side
// contradicts, the other value is forced and the whole surviving trial is
// adopted; if neither contradicts, every cell both trials agree on is
// forced. Repeat rounds until a full pass moves nothing.
// Returns 1 ok, 0 contradiction, -1 budget exhausted.
function probeAll(grid, W, H, rowClues, colClues) {
  const N = W * H;
  for (let round = 0; round < 12; round++) {
    let moved = false;
    for (let idx = 0; idx < N; idx++) {
      if (grid[idx] !== -1) continue;
      if (over()) return -1;
      const r = (idx / W) | 0, c = idx % W;
      const seeds = [r, H + c];
      const ta = grid.slice();
      ta[idx] = 1;
      const ra = propagate(ta, W, H, rowClues, colClues, seeds);
      if (ra === -1) return -1;
      if (ra === 0) {
        grid[idx] = 0;
        const rr = propagate(grid, W, H, rowClues, colClues, seeds);
        if (rr === -1) return -1;
        if (rr === 0) return 0;
        moved = true;
        continue;
      }
      const tb = grid.slice();
      tb[idx] = 0;
      const rb = propagate(tb, W, H, rowClues, colClues, seeds);
      if (rb === -1) return -1;
      if (rb === 0) {
        const s2 = adopt(grid, ta, W, H);
        const rr = propagate(grid, W, H, rowClues, colClues, s2);
        if (rr === -1) return -1;
        if (rr === 0) return 0;
        moved = true;
        continue;
      }
      let any = false;
      const adopted = [];
      for (let i = 0; i < N; i++) {
        if (grid[i] === -1 && ta[i] !== -1 && ta[i] === tb[i]) { grid[i] = ta[i]; adopted.push(i); any = true; }
      }
      if (any) {
        const s3 = [];
        const seen = new Uint8Array(H + W);
        for (const i of adopted) {
          const rr2 = (i / W) | 0, cc = i % W;
          if (!seen[rr2]) { seen[rr2] = 1; s3.push(rr2); }
          if (!seen[H + cc]) { seen[H + cc] = 1; s3.push(H + cc); }
        }
        const rr = propagate(grid, W, H, rowClues, colClues, s3.length ? s3 : null);
        if (rr === -1) return -1;
        if (rr === 0) return 0;
        moved = true;
      }
    }
    if (!moved) break;
  }
  return 1;
}

function isComplete(grid) {
  for (let i = 0; i < grid.length; i++) if (grid[i] === -1) return false;
  return true;
}

function unknownCount(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === -1) n++;
  return n;
}

// Deterministic DFS: when the grid is near-solved, probe first; otherwise
// branch on the first unknown cell of the most-constrained line (fewest
// unknowns), filled first, propagating after each guess.
function dfs(grid, W, H, rowClues, colClues) {
  if (over()) return null;
  if (unknownCount(grid) <= 600) {
    const pr = probeAll(grid, W, H, rowClues, colClues);
    if (pr !== 1) return null;
    if (isComplete(grid)) return grid;
  }
  let bestUnknown = 1e9, bestCell = -1;
  for (let r = 0; r < H; r++) {
    let u = 0, first = -1;
    for (let c = 0; c < W; c++) {
      if (grid[r * W + c] === -1) { u++; if (first < 0) first = r * W + c; }
    }
    if (u > 0 && u < bestUnknown) { bestUnknown = u; bestCell = first; }
  }
  for (let c = 0; c < W; c++) {
    let u = 0, first = -1;
    for (let r = 0; r < H; r++) {
      if (grid[r * W + c] === -1) { u++; if (first < 0) first = r * W + c; }
    }
    if (u > 0 && u < bestUnknown) { bestUnknown = u; bestCell = first; }
  }
  if (bestCell === -1) return grid;
  const idx = bestCell, r = (idx / W) | 0, c = idx % W;
  for (let v = 1; v >= 0; v--) {
    if (over()) return null;
    const trial = grid.slice();
    trial[idx] = v;
    const res = propagate(trial, W, H, rowClues, colClues, [r, H + c]);
    if (res === -1) return null;
    if (res === 0) continue;
    if (isComplete(trial)) return trial;
    const out = dfs(trial, W, H, rowClues, colClues);
    if (out) return out;
  }
  return null;
}

function parseClue(s) {
  const t = s.trim();
  if (t === '0' || t === '') return [];
  return t.split(/\s+/).map(Number);
}

function solvePuzzle(text) {
  const lines = text.split('\n').map((s) => s.trim()).filter((s) => s.length > 0);
  const [W, H] = lines[0].split(/\s+/).map(Number);
  const rowClues = [];
  const colClues = [];
  for (let r = 0; r < H; r++) rowClues.push(parseClue(lines[1 + r]));
  for (let c = 0; c < W; c++) colClues.push(parseClue(lines[1 + H + c]));
  const grid = new Int8Array(W * H).fill(-1);
  budget = 40000 + 50 * W * H;
  steps = 0;
  let res = propagate(grid, W, H, rowClues, colClues, null);
  if (res === 1 && !isComplete(grid)) {
    res = probeAll(grid, W, H, rowClues, colClues);
  }
  // Only search when probing got the puzzle close; a far-from-solved grid
  // cannot be finished inside the step budget, so keep the partial answer
  // and save the remaining budget for the other puzzles.
  if (res === 1 && !isComplete(grid) && unknownCount(grid) <= 1500) {
    const out = dfs(grid, W, H, rowClues, colClues);
    if (out) grid.set(out);
  }
  let out = '';
  for (let r = 0; r < H; r++) {
    for (let c = 0; c < W; c++) out += grid[r * W + c] === 1 ? '#' : '.';
    out += '\n';
  }
  return out;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
totalBudget = 500000;
for (const id of readdirSync(I).sort()) {
  const p = join(I, id, 'puzzle.txt');
  if (!existsSync(p)) continue;
  const sol = solvePuzzle(readFileSync(p, 'utf8'));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), sol);
}
