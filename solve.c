// Optimal Rubik's Cube solver core: IDA* in the half-turn metric, pruned by the exact phase-1 distance (to
// <U,D,R2,L2,F2,B2>) in all three axes at once, from one table over flip x UD-slice x twist reduced by the 16
// symmetries that keep the UD axis (64,430 classes x 2,187 twists, one byte each). Built to WASM for main.ts;
// `cc -O2 -DNATIVE solve.c` gives a command-line build for experiments.
#ifdef NATIVE
#include <stdio.h>
#include <stdlib.h>
#endif
typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;

typedef struct { u8 cp[8], co[8], ep[12], eo[12]; } Cube;

#define NCLS 64430
#define NTW 2187
static Cube MV[18], SY[16], URF3, URF3I;
static int SYINV[16], MMAP[3][18];
static u16 TWM[NTW][18], FLM[2048][18], SLM[495][18], TWC[NTW][16], STAB[NCLS];
static u32 FSC[495 * 2048], REP[NCLS];
static u8 T[NCLS * NTW + 8] __attribute__((aligned(8)));
typedef unsigned long long __attribute__((may_alias)) u64a; // for reading T eight entries at a time
// Phase 2 (inside <U,D,R2,L2,F2,B2>): corner permutation, UD-edge permutation and slice permutation, the 10 moves G1.
static const u8 G1[10] = {0, 1, 2, 9, 10, 11, 4, 7, 13, 16};
static u16 CPM[40320][18], EPM[40320][10];
static u8 SPM[24][10], P2C[40320 * 24], P2E[40320 * 24];

// The six clockwise face turns U R F D L B (cubie permutations and orientation changes, Kociemba's numbering), then
// the symmetry generators: 120 degrees about URF-DBL, 180 about F-B, 90 about U-D, and the L-R mirror.
static const u8 GEN[10][40] = {
  {3,0,1,2,4,5,6,7, 0,0,0,0,0,0,0,0, 3,0,1,2,4,5,6,7,8,9,10,11, 0,0,0,0,0,0,0,0,0,0,0,0},
  {4,1,2,0,7,5,6,3, 2,0,0,1,1,0,0,2, 8,1,2,3,11,5,6,7,4,9,10,0, 0,0,0,0,0,0,0,0,0,0,0,0},
  {1,5,2,3,0,4,6,7, 1,2,0,0,2,1,0,0, 0,9,2,3,4,8,6,7,1,5,10,11, 0,1,0,0,0,1,0,0,1,1,0,0},
  {0,1,2,3,5,6,7,4, 0,0,0,0,0,0,0,0, 0,1,2,3,5,6,7,4,8,9,10,11, 0,0,0,0,0,0,0,0,0,0,0,0},
  {0,2,6,3,4,1,5,7, 0,1,2,0,0,2,1,0, 0,1,10,3,4,5,9,7,8,2,6,11, 0,0,0,0,0,0,0,0,0,0,0,0},
  {0,1,3,7,4,5,2,6, 0,0,1,2,0,0,2,1, 0,1,2,11,4,5,6,10,8,9,3,7, 0,0,0,1,0,0,0,1,0,0,1,1},
  {0,4,5,1,3,7,6,2, 1,2,1,2,2,1,2,1, 1,8,5,9,3,11,7,10,0,4,6,2, 1,0,1,0,1,0,1,0,1,1,1,1},
  {5,4,7,6,1,0,3,2, 0,0,0,0,0,0,0,0, 6,5,4,7,2,1,0,3,9,8,11,10, 0,0,0,0,0,0,0,0,0,0,0,0},
  {3,0,1,2,7,4,5,6, 0,0,0,0,0,0,0,0, 3,0,1,2,7,4,5,6,11,8,9,10, 0,0,0,0,0,0,0,0,1,1,1,1},
  {1,0,3,2,5,4,7,6, 3,3,3,3,3,3,3,3, 2,1,0,3,6,5,4,7,9,8,11,10, 0,0,0,0,0,0,0,0,0,0,0,0},
};

static void load(Cube *c, const u8 *g) {
  for (int i = 0; i < 8; i++) c->cp[i] = g[i], c->co[i] = g[8 + i];
  for (int i = 0; i < 12; i++) c->ep[i] = g[16 + i], c->eo[i] = g[28 + i];
}
static void ident(Cube *c) {
  for (int i = 0; i < 8; i++) c->cp[i] = i, c->co[i] = 0;
  for (int i = 0; i < 12; i++) c->ep[i] = i, c->eo[i] = 0;
}
// r = a then b. Corner orientations 3..5 mark mirrored cubes (Kociemba's convention).
static void mul(const Cube *a, const Cube *b, Cube *r) {
  Cube t;
  for (int i = 0; i < 8; i++) {
    int x = a->co[b->cp[i]], y = b->co[i], o;
    t.cp[i] = a->cp[b->cp[i]];
    if (x < 3) o = y < 3 ? (x + y) % 3 : (x + y >= 6 ? x + y - 3 : x + y);
    else o = y < 3 ? (x - y < 3 ? x - y + 3 : x - y) : (x - y < 0 ? x - y + 3 : x - y);
    t.co[i] = o;
  }
  for (int i = 0; i < 12; i++) t.ep[i] = a->ep[b->ep[i]], t.eo[i] = (a->eo[b->ep[i]] + b->eo[i]) & 1;
  *r = t;
}
static int same(const Cube *a, const Cube *b) {
  for (int i = 0; i < 8; i++) if (a->cp[i] != b->cp[i] || a->co[i] != b->co[i]) return 0;
  for (int i = 0; i < 12; i++) if (a->ep[i] != b->ep[i] || a->eo[i] != b->eo[i]) return 0;
  return 1;
}
// s x s^-1 (si = s^-1)
static void conj(const Cube *x, const Cube *s, const Cube *si, Cube *r) { Cube t; mul(s, x, &t); mul(&t, si, r); }

static int Cnk(int n, int k) {
  if (k > n) return 0;
  int r = 1;
  for (int i = 0; i < k; i++) r = r * (n - i) / (i + 1);
  return r;
}
static int twist(const Cube *c) { int t = 0; for (int i = 0; i < 7; i++) t = 3 * t + c->co[i] % 3; return t; }
static int flip(const Cube *c) { int f = 0; for (int i = 0; i < 11; i++) f = 2 * f + c->eo[i]; return f; }
static int slice(const Cube *c) {
  int a = 0, x = 0;
  for (int j = 11; j >= 0; j--) if (c->ep[j] >= 8) a += Cnk(11 - j, x + 1), x++;
  return a;
}
static void setTwist(Cube *c, int t) {
  int s = 0;
  for (int i = 6; i >= 0; i--) c->co[i] = t % 3, s += t % 3, t /= 3;
  c->co[7] = (15 - s) % 3;
}
static void setFlip(Cube *c, int f) {
  int s = 0;
  for (int i = 10; i >= 0; i--) c->eo[i] = f & 1, s += f & 1, f >>= 1;
  c->eo[11] = s & 1;
}
static void setSlice(Cube *c, int a) {
  int x = 4, o = 0;
  for (int j = 0; j < 12; j++) c->ep[j] = 255;
  for (int j = 0; j < 12; j++) if (x > 0 && a - Cnk(11 - j, x) >= 0) a -= Cnk(11 - j, x), c->ep[j] = 12 - x--;
  for (int j = 0; j < 12; j++) if (c->ep[j] == 255) c->ep[j] = o++;
}

// Permutation ranks (Lehmer code) of n entries.
static int rank(const u8 *a, int n) {
  int r = 0;
  for (int i = 0; i < n; i++) {
    int c = 0;
    for (int j = i + 1; j < n; j++) c += a[j] < a[i];
    r = r * (n - i) + c;
  }
  return r;
}
static void unrank(int r, int n, u8 *a, int base) {
  int d[8], av[8];
  for (int i = n - 1; i >= 0; i--) d[i] = r % (n - i), r /= n - i;
  for (int i = 0; i < n; i++) av[i] = i;
  for (int i = 0; i < n; i++) {
    a[i] = base + av[d[i]];
    for (int j = d[i]; j < n - 1; j++) av[j] = av[j + 1];
  }
}
static void bfs2(u8 *P, int which) {
  for (int i = 0; i < 40320 * 24; i++) P[i] = 255;
  P[0] = 0;
  for (int d = 0, more = 1; more; d++) {
    more = 0;
    for (int i = 0; i < 40320 * 24; i++) {
      if (P[i] != d) continue;
      int x = i / 24, s = i % 24;
      for (int k = 0; k < 10; k++) {
        int j = (which ? EPM[x][k] : CPM[x][G1[k]]) * 24 + SPM[s][k];
        if (P[j] == 255) P[j] = d + 1, more = 1;
      }
    }
  }
}

// Marks entry (c, t) and its equivalents under the class's stabilising symmetries.
static void mark(u32 c, int t, int d) {
  u8 *row = T + c * NTW;
  row[t] = d;
  for (u32 m = STAB[c], s = 0; m; m >>= 1, s++) if (m & 1) row[TWC[t][s]] = d;
}
// Corner permutation x twist, reduced by the same 16 symmetries: CPC maps a permutation to class<<4|sym, CT holds
// the exact distance of every class x twist (at most 11), a bound on the whole remaining solution.
#define NCC 2768
static u16 CPC[40320], CREP[NCC], CSTAB[NCC];
static u8 CT[NCC * NTW];
static void cmark(u32 c, int t, int d) {
  u8 *row = CT + c * NTW;
  row[t] = d;
  for (u32 m = CSTAB[c], s = 0; m; m >>= 1, s++) if (m & 1) row[TWC[t][s]] = d;
}
static inline u32 idx(int fl, int sl, int tw) {
  u32 v = FSC[sl * 2048 + fl];
  return (v >> 4) * NTW + TWC[tw][v & 15];
}

void init(void) {
  Cube c, d;
  for (int f = 0; f < 6; f++) {
    load(&MV[3 * f], GEN[f]);
    mul(&MV[3 * f], &MV[3 * f], &MV[3 * f + 1]);
    mul(&MV[3 * f + 1], &MV[3 * f], &MV[3 * f + 2]);
  }
  // The 16 symmetries F2^a U4^b LR2^c.
  Cube f2, u4, lr;
  load(&f2, GEN[7]), load(&u4, GEN[8]), load(&lr, GEN[9]), load(&URF3, GEN[6]);
  mul(&URF3, &URF3, &URF3I);
  ident(&c);
  for (int s = 0; s < 16; s++) {
    SY[s] = c;
    mul(&c, &lr, &c);
    if (s % 2 == 1) mul(&c, &u4, &c);
    if (s % 8 == 7) mul(&c, &f2, &c);
  }
  ident(&d);
  for (int s = 0; s < 16; s++) for (int u = 0; u < 16; u++) { mul(&SY[s], &SY[u], &c); if (same(&c, &d)) SYINV[s] = u; }
  // MMAP[a][m]: move m of the cube as seen in axis view a (the cube conjugated by URF3^a).
  for (int m = 0; m < 18; m++) {
    MMAP[0][m] = m;
    Cube x = MV[m];
    for (int a = 1; a < 3; a++) {
      conj(&x, &URF3, &URF3I, &x);
      for (int k = 0; k < 18; k++) if (same(&x, &MV[k])) MMAP[a][m] = k;
    }
  }
  ident(&c);
  for (int i = 0; i < NTW; i++) {
    setTwist(&c, i);
    for (int m = 0; m < 18; m++) mul(&c, &MV[m], &d), TWM[i][m] = twist(&d);
    for (int s = 0; s < 16; s++) conj(&c, &SY[s], &SY[SYINV[s]], &d), TWC[i][s] = twist(&d);
  }
  ident(&c);
  for (int i = 0; i < 2048; i++) { setFlip(&c, i); for (int m = 0; m < 18; m++) mul(&c, &MV[m], &d), FLM[i][m] = flip(&d); }
  ident(&c);
  for (int i = 0; i < 495; i++) { setSlice(&c, i); for (int m = 0; m < 18; m++) mul(&c, &MV[m], &d), SLM[i][m] = slice(&d); }
  for (int i = 0; i < 40320; i++) {
    ident(&c);
    unrank(i, 8, c.cp, 0);
    for (int m = 0; m < 18; m++) mul(&c, &MV[m], &d), CPM[i][m] = rank(d.cp, 8);
    ident(&c);
    unrank(i, 8, c.ep, 0);
    for (int k = 0; k < 10; k++) mul(&c, &MV[G1[k]], &d), EPM[i][k] = rank(d.ep, 8);
  }
  for (int i = 0; i < 24; i++) {
    ident(&c);
    unrank(i, 4, c.ep + 8, 8);
    for (int k = 0; k < 10; k++) mul(&c, &MV[G1[k]], &d), SPM[i][k] = rank(d.ep + 8, 4);
  }
  bfs2(P2C, 0), bfs2(P2E, 1);
  // Symmetry classes of flip x slice.
  for (u32 i = 0; i < 495 * 2048; i++) FSC[i] = ~0u;
  u32 n = 0;
  for (u32 i = 0; i < 495 * 2048; i++) {
    if (FSC[i] != ~0u) continue;
    ident(&c);
    setSlice(&c, i / 2048), setFlip(&c, i % 2048);
    REP[n] = i;
    for (int s = 0; s < 16; s++) {
      conj(&c, &SY[s], &SY[SYINV[s]], &d);
      u32 j = slice(&d) * 2048 + flip(&d);
      if (FSC[j] == ~0u) FSC[j] = n << 4 | SYINV[s];
      if (j == i) STAB[n] |= 1 << s;
    }
    n++;
  }
  // Distances: breadth-first to depth 9 (exact); every entry left is at 10 or more and reads 10 (95% of them are 10;
  // the exact 11s and 12s would cost the slowest passes for a bound only 2.7% of entries would gain).
  for (u32 i = 0; i < NCLS * NTW; i++) T[i] = 255;
  mark(FSC[0] >> 4, 0, 0);
  for (int d = 0; d < 9; d++)
    for (u32 i = 0; i < NCLS * NTW; i++) {
      // Eight unreached entries at once (until the last levels nearly every entry is unreached).
      if (!(i & 7) && ((const u64a *)T)[i >> 3] == ~0ull) { i += 7; continue; }
      if (T[i] != d) continue;
      u32 r = REP[i / NTW];
      int fl = r % 2048, sl = r / 2048, tw = i % NTW;
      u32 j[18];
      for (int m = 0; m < 18; m++) j[m] = FSC[SLM[sl][m] * 2048 + FLM[fl][m]];
      for (int m = 0; m < 18; m++) j[m] = (j[m] >> 4) * NTW + TWC[TWM[tw][m]][j[m] & 15];
      for (int m = 0; m < 18; m++) if (T[j[m]] == 255) mark(j[m] / NTW, j[m] % NTW, d + 1);
    }
  for (u32 i = 0; i < NCLS * NTW; i++) if (T[i] == 255) T[i] = 10;
  // Corners: symmetry classes of the corner permutation, then exact distances of class x twist (all 18 moves).
  for (int i = 0; i < 40320; i++) CPC[i] = 0xFFFF;
  n = 0;
  for (int i = 0; i < 40320; i++) {
    if (CPC[i] != 0xFFFF) continue;
    ident(&c);
    unrank(i, 8, c.cp, 0);
    CREP[n] = i;
    for (int s = 0; s < 16; s++) {
      conj(&c, &SY[s], &SY[SYINV[s]], &d);
      int j = rank(d.cp, 8);
      if (CPC[j] == 0xFFFF) CPC[j] = n << 4 | SYINV[s];
      if (j == i) CSTAB[n] |= 1 << s;
    }
    n++;
  }
  for (u32 i = 0; i < NCC * NTW; i++) CT[i] = 255;
  cmark(CPC[0] >> 4, 0, 0);
  for (int d = 0, more = 1; more; d++) {
    more = 0;
    for (u32 i = 0; i < NCC * NTW; i++) {
      if (CT[i] != d) continue;
      int r = CREP[i / NTW], tw = i % NTW;
      for (int m = 0; m < 18; m++) {
        u32 v = CPC[CPM[r][m]], j = (v >> 4) * NTW + TWC[TWM[tw][m]][v & 15];
        if (CT[j] == 255) cmark(v >> 4, j % NTW, d + 1), more = 1;
      }
    }
  }
}

// ---------------------------------------------------------------- search
// A view: a side (0: the cube X; 1: its inverse, whose solutions reversed and inverted solve X) and a premove tail Q
// of k moves. Two-phase on Q*Y (Q, then Y) finds solutions A B of it; then Y A B Q = 1, so the solution found ends
// with Q, and its G1 run B (phase 2) may sit up to k moves before the end. Phase 1 takes one axis of the view to G1
// in exactly PL moves; the phase-1 distance in all three axes bounds the whole remaining length, so running every
// level (premoves plus phase-1 moves) up to NT completes the search, and each solution found lowers NT.
static Cube START[2];
static int PA, PL, NT, BESTN, QK, NV, KMAX = 4;
static int SOL[32], P2S[32], BEST[32], MINV[3][18];
static long long NODES, LIMIT;
static int CO[32][9], HB[32][3], HV[32][18][3], CPG[32], CTL = 9;
// Where a search stopped (level, view, axis, depth, then the moves to that node), so a later call can carry it on
// from that node; RS[0] = -1 when it ran to the end.
int RS[40];
// RES: the depth of the node a search carried on is stopped at, while the search replays the path RP to it.
static int RES = -1;
#define RP (RS + 4)
typedef struct { Cube y; int co[9], h[3]; u8 q[4], k, side; } View;
#define MAXV 100000 // 2 sides x premove tails of up to 4 moves: 94,484 views
static View VW[MAXV];
static const View *CV;
static int INVM(int m) { return 3 * (m / 3) + 2 - m % 3; }

static int p2(int cp, int ep, int sp, int g, int left, int last) {
  if (left == 0) return cp == 0 && ep == 0 && sp == 0;
  NODES++;
  for (int k = 0; k < 10; k++) {
    int m = G1[k], f = m / 3;
    if (f == last || f + 3 == last) continue;
    int c = CPM[cp][m], e = EPM[ep][k], s = SPM[sp][k];
    if (P2C[c * 24 + s] >= left || P2E[e * 24 + s] >= left) continue;
    P2S[g] = m;
    if (p2(c, e, s, g + 1, left - 1, f)) return 1;
  }
  return 0;
}

// Merges neighbours on one face (also across a move on the opposite face, which commutes) until none are left.
static int simplify(int *s, int n) {
  for (int i = 0; i + 1 < n; i++) {
    int j = i + 1;
    if (s[j] / 3 != s[i] / 3 && j + 1 < n && s[j] / 3 % 3 == s[i] / 3 % 3 && s[j + 1] / 3 == s[i] / 3) j++;
    if (s[j] / 3 != s[i] / 3) continue;
    int q = (s[i] % 3 + s[j] % 3 + 2) % 4; // quarter turns: move power p turns p + 1
    for (int k = j; k + 1 < n; k++) s[k] = s[k + 1];
    n--;
    if (q) s[i] = s[i] / 3 * 3 + q - 1;
    else { for (int k = i; k + 1 < n; k++) s[k] = s[k + 1]; n--; }
    i = -1;
  }
  return n;
}

// Phase 2 from a phase-1 leaf; records a solution and lowers NT when it finds one within NT moves.
static void leaf(int last) {
  Cube x = CV->y;
  for (int i = 0; i < PL; i++) mul(&x, &MV[SOL[i]], &x);
  for (int a = 0; a < PA; a++) conj(&x, &URF3, &URF3I, &x);
  int cp = rank(x.cp, 8), ep = rank(x.ep, 8), sp = rank(x.ep + 8, 4);
  int h = P2C[cp * 24 + sp], h2 = P2E[ep * 24 + sp];
  if (h2 > h) h = h2;
  for (int d = h; PL + d + QK <= NT; d++) {
    if (!p2(cp, ep, sp, 0, d, last)) continue;
    int n = 0, s[40];
    for (int i = 0; i < PL; i++) s[n++] = SOL[i];
    for (int i = 0; i < d; i++) s[n++] = MINV[PA][P2S[i]];
    for (int i = 0; i < QK; i++) s[n++] = CV->q[i];
    n = simplify(s, n);
    for (int i = 0; i < n; i++) BEST[i] = CV->side ? INVM(s[n - 1 - i]) : s[i];
    BESTN = n, NT = n - 1;
#ifdef NATIVE
    if (getenv("TRACE")) fprintf(stderr, "  found %d = %d + %d + %d (side %d axis %d) at %lld nodes\n", n, PL, d, QK, CV->side, PA, NODES);
#endif
    return;
  }
}

// CO[g]: flip, slice, twist after g moves in each axis; HB[g]: bounds on their phase-1 distances. Children are
// checked one axis at a time so the table reads of all children are in flight together. A move changes a phase-1
// distance by at most one, so a child whose parent's bound plus one already passes skips the table and inherits it.
static int dfs(int g, int last) {
  if (PL + QK > NT) return 0;
  if (g == RES) RES = -1;
  if (++NODES > LIMIT && BESTN >= 0) {
    RS[3] = g;
    for (int i = 0; i < g; i++) RS[4 + i] = SOL[i];
    return -1;
  }
  int *p = CO[g], *hb = HB[g], left = NT - QK - g, pl = PL - g;
  if (pl == 0) {
    const int *q = p + 3 * PA;
    if (q[0] | q[1] | q[2]) return 0;
    if (g) {
      // A last phase-1 move inside G1 repeats a shorter phase 1.
      int x = MMAP[PA][SOL[g - 1]];
      if (x / 3 % 3 == 0 || x % 3 == 1) return 0;
    }
    leaf(g ? MMAP[PA][SOL[g - 1]] / 3 : -1);
    return 0;
  }
  int ms[18], ci[18], n = 0, k;
  u32 v[18];
  for (int m = 0; m < 18; m++) if (m / 3 != last && m / 3 + 3 != last) ci[n] = n, ms[n++] = m;
  for (int a = 0; a < 3; a++) {
    const int *q = p + 3 * a;
    int b = a == PA ? pl : left;
    if (hb[a] + 1 < b) { for (int i = 0; i < n; i++) HV[g][ci[i]][a] = hb[a] + 1; continue; }
    for (int i = 0; i < n; i++) { int m = MMAP[a][ms[i]]; v[i] = FSC[SLM[q[1]][m] * 2048 + FLM[q[0]][m]]; }
    for (int i = 0; i < n; i++) { int m = MMAP[a][ms[i]]; v[i] = T[(v[i] >> 4) * NTW + TWC[TWM[q[2]][m]][v[i] & 15]]; }
    for (int i = k = 0; i < n; i++) if (v[i] < b) HV[g][ci[i]][a] = v[i], ms[k] = ms[i], ci[k++] = ci[i];
    n = k;
  }
  // The corners bound the whole remaining length too (they are at most 11 moves from solved). Their permutation is
  // followed only below the first node where that can prune (CPG[g] = -1 above it).
  if (left <= CTL) {
    if (CPG[g] < 0) {
      CPG[g] = CPG[0];
      for (int i = 0; i < g; i++) CPG[g] = CPM[CPG[g]][SOL[i]];
    }
    for (int i = 0; i < n; i++) v[i] = CPC[CPM[CPG[g]][ms[i]]];
    for (int i = 0; i < n; i++) v[i] = CT[(v[i] >> 4) * NTW + TWC[TWM[p[2]][ms[i]]][v[i] & 15]];
    for (int i = k = 0; i < n; i++) if (v[i] < left) ms[k] = ms[i], ci[k++] = ci[i];
    n = k;
  }
  for (int i = 0; i < n; i++) {
    int m = ms[i], *c = CO[g + 1];
    CPG[g + 1] = left <= CTL ? CPM[CPG[g]][m] : -1;
    // Carrying a search on: skip the children before the path to the node it stopped at.
    if (g < RES) {
      if (m < RP[g]) continue;
      if (m > RP[g]) RES = -1;
    }
    for (int a = 0; a < 3; a++) {
      int x = MMAP[a][m];
      c[3 * a] = FLM[p[3 * a]][x], c[3 * a + 1] = SLM[p[3 * a + 1]][x], c[3 * a + 2] = TWM[p[3 * a + 2]][x];
      HB[g + 1][a] = HV[g][ci[i]][a];
    }
    SOL[g] = m;
    if (dfs(g + 1, m / 3) < 0) return -1;
  }
  return 0;
}

static const u8 CF[8][3] = {{8,9,20},{6,18,38},{0,36,47},{2,45,11},{29,26,15},{27,44,24},{33,53,42},{35,17,51}};
static const u8 EF[12][2] = {{5,10},{7,19},{3,37},{1,46},{32,16},{28,25},{30,43},{34,52},{23,12},{21,41},{50,39},{48,14}};

// Facelet string (letters URFDLB) -> START[0]. Returns 0 if it names no cube.
static int parse(const char *s) {
  int f[54];
  Cube *c = &START[0];
  for (int i = 0; i < 54; i++) {
    const char *k = "URFDLB";
    int v = 0;
    while (k[v] && k[v] != s[i]) v++;
    if (v == 6) return 0;
    f[i] = v;
  }
  for (int i = 0; i < 8; i++) {
    int o = 0;
    while (o < 3 && f[CF[i][o]] % 3) o++;
    if (o == 3) return 0;
    int c1 = f[CF[i][(o + 1) % 3]], c2 = f[CF[i][(o + 2) % 3]], j;
    for (j = 0; j < 8; j++) if (CF[j][1] / 9 == c1 && CF[j][2] / 9 == c2) break;
    if (j == 8) return 0;
    c->cp[i] = j, c->co[i] = o;
  }
  for (int i = 0; i < 12; i++) {
    int a = f[EF[i][0]], b = f[EF[i][1]], j;
    for (j = 0; j < 12; j++) {
      if (EF[j][0] / 9 == a && EF[j][1] / 9 == b) { c->eo[i] = 0; break; }
      if (EF[j][0] / 9 == b && EF[j][1] / 9 == a) { c->eo[i] = 1; break; }
    }
    if (j == 12) return 0;
    c->ep[i] = j;
  }
  return 1;
}
static void inverse(const Cube *c, Cube *y) {
  for (int i = 0; i < 8; i++) y->cp[c->cp[i]] = i, y->co[c->cp[i]] = (3 - c->co[i]) % 3;
  for (int i = 0; i < 12; i++) y->ep[c->ep[i]] = i, y->eo[c->ep[i]] = c->eo[i];
}

// Every premove tail of exactly k moves (in solution order, q[0] first), applied in front of y.
static void premoves(const Cube *y, u8 *q, int n, int k, int side) {
  if (n == k) {
    if (NV == MAXV) return;
    View *v = &VW[NV++];
    Cube c = *y;
    v->y = c, v->k = k, v->side = side;
    for (int i = 0; i < k; i++) v->q[i] = q[i];
    for (int a = 0; a < 3; a++) {
      v->co[3 * a] = flip(&c), v->co[3 * a + 1] = slice(&c), v->co[3 * a + 2] = twist(&c);
      v->h[a] = T[idx(v->co[3 * a], v->co[3 * a + 1], v->co[3 * a + 2])];
      if (a < 2) conj(&c, &URF3, &URF3I, &c);
    }
    return;
  }
  for (int m = 0; m < 18; m++) {
    if (n && (q[0] / 3 == m / 3 || q[0] / 3 + 3 == m / 3)) continue;
    u8 r[4];
    Cube z;
    r[0] = m;
    for (int i = 0; i < n; i++) r[i + 1] = q[i];
    mul(&MV[m], y, &z);
    premoves(&z, r, n + 1, k, side);
  }
}

static char KS[54];
static int KB = -1; // the views in VW are those of cube KS, with tails of up to KB moves
int KEEP = 2; // when the level reaches NT - KEEP, only the plain view of the cube runs (it alone completes the search)


// Solves the cube named by facelets s within `limit` nodes; returns the length of BEST, or -1 when none was found.
// A call with nt < 20 carries on a search that stopped at RS, with a solution of nt + 1 moves already in hand.
int solve(const char *s, long long limit, int nt) {
  int l0 = nt < 20 ? RS[0] : 0, i0 = nt < 20 ? RS[1] : 0, a0 = nt < 20 ? RS[2] : 0;
  NODES = 0, RS[0] = -1;
  if (!parse(s)) return -1;
  for (int a = 0; a < 3; a++) for (int m = 0; m < 18; m++) MINV[a][MMAP[a][m]] = m;
  inverse(&START[0], &START[1]);
  // The views, unless the last call built them for this cube already; from level NT - KEEP on, only the plain view
  // runs, so a search carried on from there needs no tails.
  int kmax = l0 >= nt - KEEP ? 0 : KMAX, same = KB >= kmax;
  for (int i = 0; i < 54; i++) same &= KS[i] == s[i];
  if (!same) {
    NV = 0;
    for (int k = 0; k <= kmax; k++) for (int side = 0; side < 2; side++) premoves(&START[side], 0, 0, k, side);
    KB = kmax;
    for (int i = 0; i < 54; i++) KS[i] = s[i];
  }
  LIMIT = limit, NT = nt, BESTN = nt < 20 ? nt + 1 : -1;
  RES = nt < 20 ? RS[3] : -1;
  for (int lv = l0; lv <= NT; lv++) {
    for (int i = lv == l0 ? i0 : 0; i < NV; i++) {
      CV = &VW[i], QK = CV->k, PL = lv - QK;
      if (PL < 0 || lv > NT || (i && lv >= NT - KEEP)) break;
      int hm = CV->h[0];
      if (CV->h[1] > hm) hm = CV->h[1];
      if (CV->h[2] > hm) hm = CV->h[2];
      if (hm > NT - QK) continue;
      for (PA = lv == l0 && i == i0 ? a0 : 0; PA < 3; PA++) {
        if (CV->h[PA] > PL || (i == 0 && PA && lv >= NT - KEEP)) continue;
        for (int j = 0; j < 9; j++) CO[0][j] = CV->co[j];
        CPG[0] = rank(CV->y.cp, 8);
        for (int a = 0; a < 3; a++) HB[0][a] = CV->h[a];
        if (dfs(0, -1) < 0) { RS[0] = lv, RS[1] = i, RS[2] = PA; return BESTN; }
        RES = -1;
      }
    }
#ifdef NATIVE
    if (getenv("TRACE")) fprintf(stderr, "    level %d NT=%d nodes=%lld\n", lv, NT, NODES);
#endif
  }
  return BESTN;
}

// The WASM interface: main.ts writes the facelets to IN (and, to carry a search on, RS), calls run(budget, nt) and
// reads BEST, NODES and RS.
char IN[64];
char *input(void) { return IN; }
int *best(void) { return BEST; }
int run(double limit, int nt) { return solve(IN, (long long)limit, nt); }
int *stop(void) { return RS; }
double used(void) { return (double)NODES; }

#ifdef NATIVE
#include <time.h>
int main(int argc, char **argv) {
  clock_t t0 = clock();
  if (getenv("KEEP")) KEEP = atoi(getenv("KEEP"));
  if (getenv("KMAX")) KMAX = atoi(getenv("KMAX"));
  if (getenv("CTL")) CTL = atoi(getenv("CTL"));
  init();
  fprintf(stderr, "init %.2fs\n", (double)(clock() - t0) / CLOCKS_PER_SEC);
  // Budget per cube (argv[1]); cubes run in sets of 10 as main.ts runs them: a first pass of BASE times the share,
  // then the rest goes, a share at a time, to the longest unfinished solution (main.ts's policy).
  long long lim = argc > 1 ? atoll(argv[1]) : 1LL << 40;
  double base = getenv("BASE") ? atof(getenv("BASE")) : 1;
  static char s[10][64];
  int Ls[10], ns[10], rs[10][40], m, cnt = 0, diff[9] = {0};
  long long tot = 0;
  double pts = 0;
  for (;;) {
    for (m = 0; m < 10 && scanf("%54s %d", s[m], &Ls[m]) == 2; m++) {}
    if (!m) break;
    long long left = lim * m;
    for (int j = 0; j < m; j++) {
      ns[j] = solve(s[j], (long long)(base * left / (m - j)), 20), left -= NODES, tot += NODES;
      for (int t = 0; t < 40; t++) rs[j][t] = RS[t];
    }
    for (;;) {
      int j = -1;
      for (int t = 0; t < m; t++) if (rs[t][0] >= 0 && (j < 0 || ns[t] > ns[j])) j = t;
      if (j < 0 || left < 1000) break;
      long long b = base < 1 ? (long long)(base * lim) : left;
      if (b > left) b = left;
      for (int t = 0; t < 40; t++) RS[t] = rs[j][t];
      ns[j] = solve(s[j], b, ns[j] - 1), left -= NODES, tot += NODES;
      for (int t = 0; t < 40; t++) rs[j][t] = RS[t];
    }
    for (int j = 0; j < m; j++) {
      int n = ns[j], L = Ls[j];
      printf("%s L=%d n=%d\n", s[j], L, n);
      int k = n - L + 4;
      diff[k < 0 ? 0 : k > 8 ? 8 : k]++;
      double r = (double)(L - 2) / n;
      pts += 200 + 800 * (r > 1 ? 1 : r * r);
      cnt++;
    }
    fflush(stdout);
  }
  fprintf(stderr, "total nodes %lld; mean points %.1f; n-L from -4..+4: %d %d %d %d %d %d %d %d %d\n", tot, pts / cnt,
          diff[0], diff[1], diff[2], diff[3], diff[4], diff[5], diff[6], diff[7], diff[8]);
}
#endif
