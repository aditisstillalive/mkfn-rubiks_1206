// Rubik's Cube solver for make.fun's rubiks-cube-solver-01 (Node 22, no dependencies): reads /input/<id>/cube.txt and
// writes the shortest half-turn-metric solution it finds to /output/<id>/solution.txt. The search runs in solve.wasm,
// built from solve.c (a two-phase search over six views with every view's phase-1 distance bounding the whole
// solution, so it ends at a proven optimum when its budget lets it). The budget counts search nodes, never the clock,
// so both executions write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { setFlagsFromString } from 'node:v8';
import { brotliDecompressSync } from 'node:zlib';

// Compile the WASM with the optimising tier from the start: the table build is one long call, which V8's baseline
// compiler would otherwise run to the end.
setFlagsFromString('--no-liftoff');

const BUDGET = +(process.argv[2] ?? 40e6); // search nodes for the whole set (about 33.5 s on a 2016 laptop core)
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// A guard for much slower hardware only (here a run takes about 33.5 s of the 60): past 50 s, each cube left gets just
// its first solution. It never fires on time, so it never changes the output then.
const t0 = Date.now();
const late = () => Date.now() - t0 > 50e3;

// solve.wasm.br: solve.c built with zig cc (wasm32, -Os), then Brotli-compressed to keep the entry small.
const wasm = new WebAssembly.Instance(new WebAssembly.Module(brotliDecompressSync(readFileSync(new URL('solve.wasm.br', import.meta.url)))));
const W = wasm.exports as any;
W.init();

const ids = readdirSync(I).filter((d) => /^i\d+$/.test(d)).sort((a, b) => +a.slice(1) - +b.slice(1));
let left = BUDGET;
type Job = { id: string; f: string; moves: number[]; stop: number[] };
// Searches cube j for `nodes` more nodes, carrying on from where it stopped when it already has a solution.
const run = (j: Job, nodes: number) => {
  new Uint8Array(W.memory.buffer, W.input(), 64).set(Buffer.from(j.f + '\0'));
  const nt = j.moves.length ? j.moves.length - 1 : 20;
  new Int32Array(W.memory.buffer, W.stop(), 40).set(j.stop);
  const n = W.run(Math.floor(nodes), nt);
  left -= W.used();
  if (n >= 0 && n <= nt) j.moves = [...new Int32Array(W.memory.buffer, W.best(), n)];
  j.stop = [...new Int32Array(W.memory.buffer, W.stop(), 40)];
};
// First pass: 0.7 of an even share of what is left (a cube that finishes early, at a proven optimum, passes its
// rest on). Then the rest goes, a share at a time, to the longest solution whose search has not finished.
const share = (0.7 * BUDGET) / ids.length;
const jobs: Job[] = ids.map((id, k) => {
  const j = { id, f: readFileSync(join(I, id, 'cube.txt'), 'utf8').trim().slice(0, 54), moves: [], stop: new Array(40).fill(0) };
  run(j, late() ? 0 : (0.7 * left) / (ids.length - k));
  return j;
});
for (let j; left >= 1000 && !late() && (j = jobs.filter((j) => j.stop[0] >= 0).sort((a, b) => b.moves.length - a.moves.length)[0]); )
  run(j, Math.min(share, left));
for (const { id, moves } of jobs) {
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map((m) => 'URFDLB'[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' ') + '\n');
}
