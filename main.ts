// Rubik's Cube solver for make.fun's rubiks-cube-solver-01 (Node 22, no dependencies): reads /input/<id>/cube.txt and
// writes the shortest half-turn-metric solution it finds to /output/<id>/solution.txt. The search runs in solve.wasm,
// built from solve.c (a two-phase search over six views with every view's phase-1 distance bounding the whole
// solution, so it ends at a proven optimum when its budget lets it). The budget counts search nodes, never the clock,
// so both executions write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { setFlagsFromString } from 'node:v8';

// Compile the WASM with the optimising tier from the start: the table build is one long call, which V8's baseline
// compiler would otherwise run to the end.
setFlagsFromString('--no-liftoff');

const BUDGET = +(process.argv[2] ?? 28e6); // search nodes for the whole set (about 21 s on a 2016 laptop core)
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const wasm = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(new URL('solve.wasm', import.meta.url))));
const W = wasm.exports as any;
W.init();

const ids = readdirSync(I).filter((d) => /^i\d+$/.test(d)).sort();
let left = BUDGET;
ids.forEach((id, k) => {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim().slice(0, 54);
  new Uint8Array(W.memory.buffer, W.input(), 64).set(Buffer.from(facelets + '\0'));
  // An even share of what is left, so a cube that finishes early (a proven optimum) passes its rest on.
  const n = W.run(Math.floor(left / (ids.length - k)));
  left -= W.used();
  const moves = n > 0 ? [...new Int32Array(W.memory.buffer, W.best(), n)] : [];
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map((m) => 'URFDLB'[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' ') + '\n');
});
