/* r7.c - exact f by two independent searches, the maximum free sets, blocked sets, box searches and blocked-extension
 * chains for 3-AP-free subsets of integer hosts.
 *
 * Round 7 of the 201(ii) continuation (22 December 2026).  Written from the definitions only:
 *   f(A)   = max |W| over W a subset of the integer set A that contains no x < y < z with x + z = 2y;
 *   p      outside A is BLOCKED for A iff f(A u {p}) = f(A);  R3(N) = f([0,N));
 *   p      is blocked iff every maximum free set of A contains a pair completed by p (Lemma 4 of the onset packet).
 *
 * Two searches that share no code path.  A value of f is reported only when both agree.
 *   A  value order.  The elements are decided from the smallest upwards.  A partial free set S (all below the candidates)
 *      and the candidate set C (the elements addable to S); the lowest candidate i is either isolated (no 3-AP with i, an
 *      element of S and a candidate, or with i and two candidates: then it is taken, since a free set that omits it is not
 *      maximum) or branched: taken (C loses i and the tops 2 v_i - v_x, x in S) or left out.  Bound at every node:
 *      |S| + |C| - g, g the number of disjoint groups, a group being two candidates y, w with a chosen a and {a, y, w} a
 *      3-AP (at most one of y, w is taken) or three candidates in 3-AP (at most two).  Modes: the maximum; every free set
 *      of a given size (the maximum free sets, once each); a free set of a given size (the first found), optionally
 *      under the constraint that no pair is completed by a given point p.
 *      3-APs are found as 2 * v_middle - v_end and (v_x + v_y) / 2.
 *   B  edge branching.  S chosen, U the undecided elements addable to S.  If no constraint lies inside S u U, S u U is
 *      free (a leaf).  For a 3-AP {a, b, c} in U every free set misses one of them: a left out; or a taken and b left
 *      out; or a, b taken and c left out.  For two undecided y, w with a chosen a and {a, y, w} a 3-AP (or a pair
 *      completed by the avoided point p): y taken, or y left out.  Taking an element removes from U the points that
 *      complete a 3-AP with it and S (or with it and p).  The same form of bound on U.  3-APs are found as
 *      a + d, a + 2d, d = 1, 2, ...   Optionally the edges are scanned from seeded start positions (diverse leaves).
 * Bound from the table (when one is given or being built): a free subset of a candidate set of diameter D has at most
 * R3(D + 1) elements; beyond the table, subadditivity over a cover by table-long intervals.  The table holds only
 * values this program has computed itself (never an outside table).
 * Every free set a search returns is validated element by element against the definition.
 *
 * Usage:
 *   r7 dissect [r3file=PATH] [nodef] [defk=K] [maxsec=S] [enumsec=S] [Aonly|Bboth] [full]
 *                                              lines "v1,v2,..." (the optional words on the command line or on a
 *                                              line) on stdin -> one JSON record per line
 *   r7 r3 A B [nodef] [defk=K] [maxsec=S] [enumsec=S] [Aonly|Bboth] [full]
 *                                              the same for the intervals [0,N), N = A..B; the table R3(m), m < N, of
 *                                              the intervals below is used as a bound (m < A: by both searches only)
 *   r7 search N L T OUT R3FILE [restarts=R]  certificate of the box [0,L) at size N, target t = T (tokens as r3c.c:
 *                                              'S', 'W' + hex host mask, 'D'); R3FILE ('' for none): the table R3(m) of
 *                                              this program (m >= L), a bound for the few hosts the greedy passes and the
 *                                              pool of earlier witnesses do not settle; summary on stdout; every D host
 *                                              is decided by both searches and printed on stdout
 *   r7 chain R3FILE CAP BUDGET [-A|-B] HOST ...  blocked-extension chains from each HOST (one JSON record)
 * Exact integer arithmetic.  Values must lie in [-5000, 5000].  Hosts have 1..191 points (dissect, chain); boxes have
 * 2 <= N <= 63, N < L <= 160 (search).
 *
 * Round 8 (23 December 2026): r8.c is r7.c with ONE addition for the exploration of blocked-extension chains, the option
 * "f=K" of dissect.  With it the two searches for f are not run: f is taken as K (the host must be a blocked extension of
 * a dissected host, so its f is known).  The record carries an empty witness, fB = -1 and agree = -1, so it can never
 * pass for a value of f that both searches gave; the blocked set is computed exactly as before (the enumeration of the
 * maximum free sets).  Nothing else changed.
 * Second addition, "noprofile": the blocked-set profile is skipped (the record then carries by = 0 and an empty blocked
 * list); it serves the table R3(81) only, where f is all that is wanted.
 * Third addition, the command "sample K TRIES SEED": a HEURISTIC sample of free K-subsets of each host of stdin (seeded
 * random greedy orders; then repeatedly a sampled set loses one to five elements and is completed in a seeded random
 * order, greedily or, when that fails, by a search with a budget of 3,000 nodes).  It proves nothing; it is
 * the prefilter of the dilated family (a centre that no pair of a sampled set
 * covers is not sum-blocking for that set exists).  Output per host: the host line, one line per sampled set, an empty line.
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define MAXN 192
#define NW 3
#define VOFF 6000
#define VR 12001
#define WMAX 20001
#define WNW ((WMAX + 63) / 64)
#define VLO (-5000)
#define VHI 5000

typedef uint64_t Mask[NW];

static int n;
static int val[MAXN];
static short idx[VR];
static int avoidp, have_avoid;      /* with have_avoid: no pair of the set may be completed by the point avoidp */
static int Rtab[10000], Rn;         /* R3(m) for m < Rn, from this program's own earlier runs (the interval bound) */

static double now_s(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + 1e-9 * ts.tv_nsec; }
static uint64_t lcg(uint64_t *st) { *st = (*st * 6364136223846793005ULL + 1442695040888963407ULL); return *st >> 33; }

static inline int bit_test(const uint64_t *w, int i) { return (int) ((w[i >> 6] >> (i & 63)) & 1ULL); }
static inline void bit_set(uint64_t *w, int i) { w[i >> 6] |= 1ULL << (i & 63); }
static inline void bit_clr(uint64_t *w, int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
static inline int popc(const uint64_t *w) { int c = 0; for (int k = 0; k < NW; k++) c += __builtin_popcountll(w[k]); return c; }
static inline int lowest(const uint64_t *w) {
    for (int k = 0; k < NW; k++) if (w[k]) return 64 * k + __builtin_ctzll(w[k]);
    return -1;
}
static inline int nextbit(const uint64_t *w, int i) {           /* the next set bit strictly above i, or -1 */
    int k = i >> 6;
    if ((i & 63) != 63) { uint64_t m = w[k] >> ((i & 63) + 1); if (m) return 64 * k + (i & 63) + 1 + __builtin_ctzll(m); }
    for (k++; k < NW; k++) if (w[k]) return 64 * k + __builtin_ctzll(w[k]);
    return -1;
}
static inline int highest(const uint64_t *w) {
    for (int k = NW - 1; k >= 0; k--) if (w[k]) return 64 * k + 63 - __builtin_clzll(w[k]);
    return -1;
}
static inline int hull_bound(int lo, int hi, int d, int nonempty) {
    /* upper bound for a free subset of a set of diameter hi - lo whose points are all congruent to lo modulo d (nonempty
     * = 0: the set is empty): it is a dilate of a set in an interval of h = (hi - lo) / d + 1 points, so has at most R3(h)
     * elements;
     * when h is beyond the table the interval is covered by q intervals of at most Rn - 1 points (subadditivity:
     * R3(a + b) <= R3(a) + R3(b)), which gives (q - 1) R3(Rn - 1) plus the rest.  Without a table (Rn <= 1) the value 2^29
     * is returned, which never prunes (hosts have at most 191 points). */
    if (!nonempty) return 0;
    if (Rn <= 1) return 1 << 29;
    int h = (hi - lo) / d + 1;
    if (h < Rn) return Rtab[h];
    int m = Rn - 1, q = (h + m - 1) / m;
    return (q - 1) * Rtab[m] + Rtab[h - (q - 1) * m];
}

static inline int interval_bound(const uint64_t *c) {
    /* an upper bound for a free subset of the candidate set c: the minimum of the bound for its hull and of the sum of the
     * bounds for its even and its odd points (a free set splits by parity, and each part is a dilate) */
    int lo = lowest(c), hi = highest(c), b1 = hull_bound(val[lo], val[hi], 1, 1);
    int elo = 0, ehi = 0, olo = 0, ohi = 0, ne = 0, no = 0;                 /* values may be negative: flags, not signs */
    for (int a = lo; a >= 0; a = nextbit(c, a)) {
        int v = val[a];
        if (!(v & 1)) { if (!ne) elo = v; ehi = v; ne = 1; } else { if (!no) olo = v; ohi = v; no = 1; }
    }
    int b2 = hull_bound(elo, ehi, 2, ne) + hull_bound(olo, ohi, 2, no);
    return b1 < b2 ? b1 : b2;
}
static inline void all_mask(uint64_t *w) {
    for (int k = 0; k < NW; k++) w[k] = 0;
    for (int i = 0; i < n; i++) bit_set(w, i);
}
static inline int in_host(int p) { return p >= VLO && p <= VHI && idx[p + VOFF] >= 0 && val[idx[p + VOFF]] == p; }
static inline int host_index(int p) { return (p >= VLO && p <= VHI) ? idx[p + VOFF] : -1; }

static inline void partners_of(int v, uint64_t *U) {
    /* the elements w with {v, w, avoidp} a 3-AP leave U */
    int vv = val[v], s = vv + avoidp, z;
    z = host_index(2 * avoidp - vv); if (z >= 0 && z != v) bit_clr(U, z);
    z = host_index(2 * vv - avoidp); if (z >= 0 && z != v) bit_clr(U, z);
    if (!(s & 1)) { z = host_index(s / 2); if (z >= 0 && z != v) bit_clr(U, z); }
}

static inline int partner_in(int v, const uint64_t *U) {
    int vv = val[v], s = vv + avoidp, z;
    z = host_index(2 * avoidp - vv); if (z >= 0 && z != v && bit_test(U, z)) return 1;
    z = host_index(2 * vv - avoidp); if (z >= 0 && z != v && bit_test(U, z)) return 1;
    if (!(s & 1)) { z = host_index(s / 2); if (z >= 0 && z != v && bit_test(U, z)) return 1; }
    return 0;
}

static void fail(const char *msg) { fprintf(stderr, "r7: %s\n", msg); exit(2); }
static void hstr_line(const int *hv, int c) { for (int i = 0; i < c; i++) printf(i ? ",%d" : "%d", hv[i]); }

static int idx_ready = 0;

static void set_host(const int *vals, int cnt) {
    if (cnt < 1 || cnt > MAXN - 1) { fprintf(stderr, "r7: host of %d points (1..%d)\n", cnt, MAXN - 1); exit(2); }
    if (!idx_ready) { memset(idx, 0xFF, sizeof idx); idx_ready = 1; }
    for (int i = 0; i < n; i++) idx[val[i] + VOFF] = -1;
    n = cnt;
    for (int i = 0; i < n; i++) {
        int v = vals[i];
        if (v < VLO || v > VHI) fail("value out of range");
        if (i && v <= vals[i - 1]) fail("host not strictly increasing");
        val[i] = v;
        idx[v + VOFF] = (short) i;
    }
}

static int free_values(const int *vs, int c) {
    /* the definition: no x != z among the elements with x + z = 2 y for an element y */
    for (int a = 0; a < c; a++) for (int b = 0; b < c; b++) {
        if (vs[a] == vs[b]) continue;
        for (int d = 0; d < c; d++) if (vs[a] + vs[b] == 2 * vs[d]) return 0;
    }
    return 1;
}

static int is_free_mask(const uint64_t *m) {
    int vs[MAXN], c = 0;
    for (int i = 0; i < n; i++) if (bit_test(m, i)) vs[c++] = val[i];
    return free_values(vs, c);
}

static int completes_pair(const uint64_t *w, int q) {
    /* does the set w (an index mask of the current host) contain a pair completed by q? */
    int vs[MAXN], c = 0;
    for (int i = 0; i < n; i++) if (bit_test(w, i)) vs[c++] = val[i];
    for (int a = 0; a < c; a++) for (int b = a + 1; b < c; b++) {
        int x = vs[a], y = vs[b];
        if (q == 2 * y - x || q == 2 * x - y || (!((x + y) & 1) && 2 * q == x + y)) return 1;
    }
    return 0;
}

/* -------------------------------------------------------------------------------------------------------------- */
/* the bound: g = number of disjoint groups (two candidates with a chosen witness, or three candidates in 3-AP)     */
/* -------------------------------------------------------------------------------------------------------------- */
static int packing(const uint64_t *c, const int *S, int ns) {
    uint64_t used[NW] = {0, 0, 0};
    int lost = 0;
    for (int y = 0; y < n; y++) {
        if (!bit_test(c, y) || bit_test(used, y)) continue;
        int z = -1, a3 = -1, vy = val[y];
        for (int t = 0; t < ns && z < 0; t++) {                 /* a chosen a and two candidates y, w with {a, y, w} a 3-AP */
            int a = val[S[t]], s = a + vy, w;
            w = host_index(2 * vy - a); if (w >= 0 && w != y && bit_test(c, w) && !bit_test(used, w)) { z = w; break; }
            w = host_index(2 * a - vy); if (w >= 0 && w != y && bit_test(c, w) && !bit_test(used, w)) { z = w; break; }
            if (!(s & 1)) { w = host_index(s / 2); if (w >= 0 && w != y && bit_test(c, w) && !bit_test(used, w)) { z = w; break; } }
        }
        if (z >= 0) { bit_set(used, y); bit_set(used, z); lost++; continue; }
        for (int a = lowest(c); a >= 0 && z < 0; a = nextbit(c, a)) {   /* three candidates in 3-AP */
            if (a == y || bit_test(used, a)) continue;
            int va = val[a], s = va + vy, w;
            w = host_index(2 * vy - va); if (w >= 0 && w != a && w != y && bit_test(c, w) && !bit_test(used, w)) { z = w; a3 = a; break; }
            w = host_index(2 * va - vy); if (w >= 0 && w != a && w != y && bit_test(c, w) && !bit_test(used, w)) { z = w; a3 = a; break; }
            if (!(s & 1)) { w = host_index(s / 2); if (w >= 0 && w != a && w != y && bit_test(c, w) && !bit_test(used, w)) { z = w; a3 = a; break; } }
        }
        bit_set(used, y);
        if (z >= 0) { bit_set(used, z); bit_set(used, a3); lost++; }
    }
    return lost;
}

/* -------------------------------------------------------------------------------------------------------------- */
/* search A                                                                                                       */
/* -------------------------------------------------------------------------------------------------------------- */
static Mask curA, bestA, unA, inA;
static int S[MAXN], ns;
static int bestc, modeA, target, foundA, stopA, earlyA;
static long long nodesA, leavesA;
static uint64_t commonC[WNW];
static int wlo, whi, wnw;
static double budgetA;
static int abortA;

static void leafA(void) {
    leavesA++;
    for (int k = 0; k < NW; k++) { unA[k] |= curA[k]; inA[k] &= curA[k]; }
    uint64_t comp[WNW];
    memset(comp, 0, sizeof(uint64_t) * (size_t) wnw);
    for (int a = 0; a < ns; a++) for (int b = a + 1; b < ns; b++) {
        int x = val[S[a]], y = val[S[b]];
        bit_set(comp, 2 * y - x - wlo); bit_set(comp, 2 * x - y - wlo);
        if (!((x + y) & 1)) bit_set(comp, (x + y) / 2 - wlo);
    }
    for (int k = 0; k < wnw; k++) commonC[k] &= comp[k];
    if (stopA) {                                                 /* stop once no window point is completed by every leaf so far */
        int left = 0;
        for (int q = wlo; q <= whi && !left; q++)
            if (!in_host(q) && ((commonC[(q - wlo) >> 6] >> ((q - wlo) & 63)) & 1ULL)) left = 1;
        if (!left) earlyA = 1;
    }
}

static int isolated(int i, const uint64_t *c) {
    /* no 3-AP {i, x, w} with x in S and w in C, and none with x, w in C; and (with a point p to be avoided) no
     * candidate w with {i, w, p} a 3-AP */
    int vi = val[i];
    if (have_avoid && partner_in(i, c)) return 0;
    for (int t = 0; t < ns; t++) { int z = host_index(2 * vi - val[S[t]]); if (z >= 0 && z != i && bit_test(c, z)) return 0; }
    for (int a = lowest(c); a >= 0; a = nextbit(c, a)) {
        if (a == i) continue;
        int va = val[a], s = va + vi, w;
        w = host_index(2 * vi - va); if (w >= 0 && w != i && bit_test(c, w)) return 0;
        w = host_index(2 * va - vi); if (w >= 0 && w != i && bit_test(c, w)) return 0;
        if (!(s & 1)) { w = host_index(s / 2); if (w >= 0 && w != i && bit_test(c, w)) return 0; }
    }
    return 1;
}

static void dfsA(uint64_t *c, int cnt) {
    int ns0 = ns;
    for (;;) {
        if (modeA == 1) { if (cnt == target) { leafA(); break; } }
        else if (modeA == 2) { if (cnt >= target) { foundA = 1; memcpy(bestA, curA, sizeof bestA); break; } }
        if (abortA || earlyA) break;
        int pc = popc(c);
        if (pc == 0) {
            if (modeA == 0 && cnt > bestc) { bestc = cnt; memcpy(bestA, curA, sizeof bestA); }
            break;
        }
        nodesA++;
        if ((nodesA & 0xFFFFF) == 0 && now_s() > budgetA) { abortA = 1; break; }
        int need = modeA == 0 ? bestc + 1 : target;
        int ib = interval_bound(c);
        if (cnt + ib < need) break;
        if (cnt + pc - packing(c, S, ns) < need) break;
        int i = lowest(c);
        if (isolated(i, c)) {                                   /* taken without branching */
            S[ns++] = i; bit_set(curA, i); bit_clr(c, i); cnt++;
            continue;
        }
        uint64_t c1[NW];
        memcpy(c1, c, sizeof c1);
        int vi = val[i];
        bit_clr(c1, i);
        for (int t = 0; t < ns; t++) { int z = host_index(2 * vi - val[S[t]]); if (z >= 0) bit_clr(c1, z); }
        if (have_avoid) partners_of(i, c1);
        S[ns++] = i; bit_set(curA, i);
        dfsA(c1, cnt + 1);
        ns--; bit_clr(curA, i);
        if (abortA || earlyA) break;
        bit_clr(c, i);                                          /* left out */
    }
    while (ns > ns0) { ns--; bit_clr(curA, S[ns]); }
}

/* -------------------------------------------------------------------------------------------------------------- */
/* search B                                                                                                       */
/* -------------------------------------------------------------------------------------------------------------- */
static Mask curB, bestB;
static int Sb[MAXN], nsb;
static int bestcB, randomB, stopB, doneB;
static uint64_t rstB;
static long long nodesB;
static double budgetB;
static int abortB;

static void remove_conf(uint64_t *U, const int *S, int ns, int v) {
    /* every w with {x, v, w} a 3-AP for some x in S (x != v) leaves U */
    int vv = val[v];
    for (int t = 0; t < ns; t++) {
        if (S[t] == v) continue;
        int a = val[S[t]], s = a + vv, z;
        z = host_index(2 * vv - a); if (z >= 0) bit_clr(U, z);
        z = host_index(2 * a - vv); if (z >= 0) bit_clr(U, z);
        if (!(s & 1)) { z = host_index(s / 2); if (z >= 0) bit_clr(U, z); }
    }
    if (have_avoid) partners_of(v, U);
}

static int find_edge(const uint64_t *U, const int *S, int ns, int *ea, int *eb, int *ec) {
    /* a constraint inside S u U: 2 = a chosen a (or the avoided point) and two undecided y, w with {a, y, w} a 3-AP
     * (every free set misses one of y, w); 3 = a 3-AP a, b, c inside U.  With randomB the scans start at seeded
     * positions. */
    static int up[MAXN];
    int nu = 0;
    for (int a = lowest(U); a >= 0; a = nextbit(U, a)) up[nu++] = a;
    int offU = randomB && nu ? (int) (lcg(&rstB) % (uint64_t) nu) : 0;
    int offS = randomB && ns ? (int) (lcg(&rstB) % (uint64_t) ns) : 0;
    for (int t0 = 0; t0 < ns; t0++) {
        int a = val[S[(t0 + offS) % ns]];
        for (int i = 0; i < nu; i++) {
            int y = up[(i + offU) % nu], vy = val[y], s = a + vy, w;
            w = host_index(2 * vy - a); if (w >= 0 && w != y && bit_test(U, w)) { *ea = y; *eb = w; return 2; }
            w = host_index(2 * a - vy); if (w >= 0 && w != y && bit_test(U, w)) { *ea = y; *eb = w; return 2; }
            if (!(s & 1)) { w = host_index(s / 2); if (w >= 0 && w != y && bit_test(U, w)) { *ea = y; *eb = w; return 2; } }
        }
    }
    if (have_avoid) {
        for (int i = 0; i < nu; i++) { int y = up[(i + offU) % nu]; if (partner_in(y, U)) { *ea = y; *eb = -1; return 2; } }
    }
    for (int i = 0; i < nu; i++) {
        int a = up[(i + offU) % nu], va = val[a];
        for (int j = i + 1; j < nu; j++) {
            int b = up[(j + offU) % nu], vb = val[b], d = vb - va, c;
            c = host_index(vb + d);
            if (c >= 0 && bit_test(U, c)) { *ea = a; *eb = b; *ec = c; return 3; }
            if (!((va + vb) & 1)) { c = host_index((va + vb) / 2); if (c >= 0 && bit_test(U, c)) { *ea = a; *eb = c; *ec = b; return 3; } }
        }
    }
    return 0;
}

static void dfsB(const uint64_t *Uin, int cnt) {
    uint64_t U[NW];
    memcpy(U, Uin, sizeof U);                                   /* this frame owns its undecided set */
    int ns0 = nsb;
    for (;;) {
        if (abortB || doneB) break;
        int pc = popc(U);
        int ib = pc ? interval_bound(U) : 0;
        if (cnt + ib <= bestcB) break;   /* no table: 2^29 */
        if (cnt + pc - packing(U, Sb, nsb) <= bestcB) break;
        int a, b, c;
        int kind = find_edge(U, Sb, nsb, &a, &b, &c);
        if (kind == 0) {                                        /* S u U is free (and avoids p) */
            bestcB = cnt + pc;
            memcpy(bestB, curB, sizeof bestB);
            for (int k = 0; k < NW; k++) bestB[k] |= U[k];
            if (stopB) doneB = 1;
            break;
        }
        nodesB++;
        if ((nodesB & 0xFFFFF) == 0 && now_s() > budgetB) { abortB = 1; break; }
        if (kind == 2) {                                        /* a taken (its partner leaves U); or a left out */
            uint64_t U2[NW];
            memcpy(U2, U, sizeof U2);
            bit_clr(U2, a);
            remove_conf(U2, Sb, nsb, a);
            Sb[nsb++] = a; bit_set(curB, a);
            dfsB(U2, cnt + 1);
            nsb--; bit_clr(curB, a);
            if (abortB || doneB) break;
            bit_clr(U, a);
            continue;
        }
        {                                                       /* a, b taken; c left out */
            uint64_t U3[NW];
            memcpy(U3, U, sizeof U3);
            bit_clr(U3, a); bit_clr(U3, b); bit_clr(U3, c);
            remove_conf(U3, Sb, nsb, a);
            Sb[nsb++] = a; bit_set(curB, a);
            remove_conf(U3, Sb, nsb, b);
            Sb[nsb++] = b; bit_set(curB, b);
            dfsB(U3, cnt + 2);
            nsb -= 2; bit_clr(curB, a); bit_clr(curB, b);
        }
        if (abortB || doneB) break;
        {                                                       /* a taken; b left out */
            uint64_t U2[NW];
            memcpy(U2, U, sizeof U2);
            bit_clr(U2, a); bit_clr(U2, b);
            remove_conf(U2, Sb, nsb, a);
            Sb[nsb++] = a; bit_set(curB, a);
            dfsB(U2, cnt + 1);
            nsb--; bit_clr(curB, a);
        }
        if (abortB || doneB) break;
        bit_clr(U, a);                                          /* a left out */
    }
    while (nsb > ns0) { nsb--; bit_clr(curB, Sb[nsb]); }
}

/* -------------------------------------------------------------------------------------------------------------- */
/* greedy lower bounds                                                                                            */
/* -------------------------------------------------------------------------------------------------------------- */
static int conflicts_any(int i, const uint64_t *m) {
    /* some x, y in m with {x, y, i} a 3-AP (i in each of the three roles) */
    int vi = val[i];
    for (int j = lowest(m); j >= 0; j = nextbit(m, j)) {
        if (j == i) continue;
        int x = val[j], s = x + vi, z;
        z = host_index(2 * vi - x); if (z >= 0 && z != i && bit_test(m, z)) return 1;
        z = host_index(2 * x - vi); if (z >= 0 && z != i && bit_test(m, z)) return 1;
        if (!(s & 1)) { z = host_index(s / 2); if (z >= 0 && z != i && bit_test(m, z)) return 1; }
    }
    return 0;
}

static int greedy(const int *order, int k, uint64_t *out) {
    uint64_t m[NW] = {0, 0, 0};
    int c = 0;
    for (int t = 0; t < n; t++) {
        int i = order[t];
        if (!conflicts_any(i, m)) {
            bit_set(m, i); c++;
            if (c == k) break;
        }
    }
    memcpy(out, m, sizeof m);
    return c;
}

static int greedy_lower(int restarts, uint64_t *best, uint64_t seed) {
    static int order[MAXN], rand_[MAXN];
    uint64_t m[NW];
    int bc = 0;
    memset(best, 0, sizeof(uint64_t) * NW);
    for (int i = 0; i < n; i++) { order[i] = i; rand_[i] = n - 1 - i; }
    if (greedy(order, n, m) > bc) { bc = popc(m); memcpy(best, m, sizeof m); }
    if (greedy(rand_, n, m) > bc) { bc = popc(m); memcpy(best, m, sizeof m); }
    uint64_t st = seed + (uint64_t) n * 7919u;
    for (int r = 0; r < restarts; r++) {
        for (int i = 0; i < n; i++) rand_[i] = i;
        for (int i = n - 1; i > 0; i--) { int j = (int) (lcg(&st) % (uint64_t) (i + 1)), t = rand_[i]; rand_[i] = rand_[j]; rand_[j] = t; }
        if (greedy(rand_, n, m) > bc) { bc = popc(m); memcpy(best, m, sizeof m); }
    }
    return bc;
}

/* -------------------------------------------------------------------------------------------------------------- */
/* exact f: A (the maximum), then B from fA - 1 (it must find the maximum again and nothing larger)               */
/* -------------------------------------------------------------------------------------------------------------- */
typedef struct { int f, fB, agree, aborted; long long nodesA, nodesB; uint64_t wit[NW]; } FRes;

static void exact_f(FRes *r, int restarts, double maxsec, int runB) {
    uint64_t g[NW];
    int gl = greedy_lower(restarts, g, 0x2545F4914F6CDD1DULL);
    have_avoid = 0;
    ns = 0; memset(curA, 0, sizeof curA);
    modeA = 0; bestc = gl - 1; memcpy(bestA, g, sizeof bestA);
    nodesA = 0; abortA = 0; earlyA = 0; stopA = 0; budgetA = now_s() + maxsec;
    uint64_t c0[NW];
    all_mask(c0);
    dfsA(c0, 0);
    r->f = bestc; r->nodesA = nodesA;
    memcpy(r->wit, bestA, sizeof bestA);
    if (!abortA && (!is_free_mask(bestA) || popc(bestA) != r->f)) { fprintf(stderr, "r7: internal error: the set of search A is not free of size f\n"); exit(3); }
    if (!runB) { r->fB = -1; r->nodesB = 0; r->aborted = abortA; r->agree = -1; return; }
    nsb = 0; memset(curB, 0, sizeof curB); memset(bestB, 0, sizeof bestB);
    Mask U0;
    all_mask(U0);
    bestcB = r->f - 1; nodesB = 0; abortB = 0; doneB = 0; stopB = 0; randomB = 0; budgetB = now_s() + maxsec;
    dfsB(U0, 0);
    r->fB = bestcB; r->nodesB = nodesB;
    if (!abortB && (!is_free_mask(bestB) || popc(bestB) != r->fB)) {
        fprintf(stderr, "r7: internal error: the set of search B is not free of size f (f=%d fB=%d popc=%d free=%d nodesB=%lld Rn=%d host:", r->f, r->fB, popc(bestB), is_free_mask(bestB), nodesB, Rn);
        for (int i = 0; i < n; i++) fprintf(stderr, " %d", val[i]);
        fprintf(stderr, ")\n");
        exit(3);
    }
    r->aborted = abortA || abortB;
    r->agree = (r->f == r->fB) && !r->aborted;
}

static int exists_free(int k, uint64_t *wit, int restarts) {
    int order[MAXN];
    uint64_t m[NW];
    have_avoid = 0;
    for (int i = 0; i < n; i++) order[i] = i;
    if (greedy(order, k, m) == k) { memcpy(wit, m, sizeof m); return 1; }
    for (int i = 0; i < n; i++) order[i] = n - 1 - i;
    if (greedy(order, k, m) == k) { memcpy(wit, m, sizeof m); return 1; }
    uint64_t st = 0x9E3779B97F4A7C15ULL + (uint64_t) k * 104729u;
    for (int r = 0; r < restarts; r++) {
        for (int i = n - 1; i > 0; i--) { int j = (int) (lcg(&st) % (uint64_t) (i + 1)), t = order[i]; order[i] = order[j]; order[j] = t; }
        if (greedy(order, k, m) == k) { memcpy(wit, m, sizeof m); return 1; }
    }
    ns = 0; memset(curA, 0, sizeof curA); memset(bestA, 0, sizeof bestA);
    modeA = 2; target = k; foundA = 0; nodesA = 0; abortA = 0; earlyA = 0; stopA = 0; budgetA = now_s() + 1e9;
    uint64_t c0[NW];
    all_mask(c0);
    dfsA(c0, 0);
    if (foundA) {
        memcpy(wit, bestA, sizeof bestA);
        if (!is_free_mask(wit) || popc(wit) != k) { fprintf(stderr, "r7: internal error: witness not free\n"); exit(3); }
    }
    return foundA;
}

/* -------------------------------------------------------------------------------------------------------------- */
/* the blocked set and the maximum free sets                                                                      */
/* -------------------------------------------------------------------------------------------------------------- */
typedef struct {
    long long maxsets; int by, capped; long dead_n, core_n, nbl, searches, bfinds;
    int dead[MAXN], core[MAXN], bl[WMAX]; int lo, hi; double seconds;
} Prof;

static int avoid_A(int f, int q, uint64_t *w) {
    /* search A, complete: a free set of size f containing no pair completed by q (the first one found), or none */
    have_avoid = 1; avoidp = q;
    ns = 0; memset(curA, 0, sizeof curA); memset(bestA, 0, sizeof bestA);
    modeA = 2; target = f; foundA = 0; nodesA = 0; abortA = 0; earlyA = 0; stopA = 0; budgetA = now_s() + 1e9;
    uint64_t c0[NW];
    all_mask(c0);
    dfsA(c0, 0);
    have_avoid = 0;
    if (!foundA) return 0;
    memcpy(w, bestA, sizeof bestA);
    if (!is_free_mask(w) || popc(w) != f || completes_pair(w, q)) { fprintf(stderr, "r7: internal error: set of search A does not avoid q\n"); exit(3); }
    return 1;
}

static int avoid_B(int f, int q, uint64_t seed, int random, int stop, uint64_t *w) {
    /* search B: the same question.  random = 1: the edges are scanned from seeded start positions;  stop = 1: the
     * search ends at the first leaf (a found set), otherwise it is complete (0 means: no such set exists) */
    have_avoid = 1; avoidp = q;
    nsb = 0; memset(curB, 0, sizeof curB); memset(bestB, 0, sizeof bestB);
    Mask U0;
    all_mask(U0);
    bestcB = f - 1; nodesB = 0; abortB = 0; doneB = 0; stopB = stop; randomB = random; rstB = seed; budgetB = now_s() + 1e9;
    dfsB(U0, 0);
    have_avoid = 0;
    if (!doneB && stop) return 0;
    if (!stop && bestcB < f) return 0;
    memcpy(w, bestB, sizeof bestB);
    if (!is_free_mask(w) || popc(w) != f || completes_pair(w, q)) { fprintf(stderr, "r7: internal error: set of search B does not avoid q\n"); exit(3); }
    return 1;
}

static void profile(Prof *p, const int *hv, int cnt, int f, double enumsec, int useB, int full) {
    /* q is blocked iff every maximum free set contains a pair completed by q.  Search A enumerates the maximum free sets
     * in the value order and intersects the points they complete.
     *   by = 1  the enumeration finished (within enumsec seconds): the number of maximum free sets, the dead and the core
     *            points, the blocked set (the window points completed by every maximum free set);
     *   by = 2  the enumeration stopped early (full = 0): the maximum free sets met so far complete no window point in
     *            common, so the blocked set is empty (their number, the dead and the core points are not known);
     *   by = 3  the enumeration reached its time limit with window points still completed by every set met: each such
     *            point q is decided separately - a maximum free set completing no pair with q (search B from seeded starts,
     *            then search A) settles q and every point that set does not complete; when neither search finds one, q is
     *            blocked (both searches are complete then). */
    int lo = 2 * hv[0] - hv[cnt - 1], hi = 2 * hv[cnt - 1] - hv[0];
    if (hi - lo >= WMAX) fail("window too large");
    wlo = lo; whi = hi; wnw = (hi - lo + 64) / 64;
    double t0 = now_s();
    p->lo = lo; p->hi = hi; p->dead_n = p->core_n = 0; p->maxsets = -1; p->capped = 0; p->nbl = 0; p->by = 0; p->searches = 0; p->bfinds = 0;
    for (int k = 0; k < NW; k++) { unA[k] = 0; inA[k] = ~0ULL; }
    for (int k = 0; k < wnw; k++) commonC[k] = ~0ULL;
    leavesA = 0; nodesA = 0; abortA = 0; earlyA = 0; stopA = !full;
    ns = 0; memset(curA, 0, sizeof curA);
    modeA = 1; target = f; budgetA = now_s() + (enumsec > 0 ? enumsec : 1e9);
    have_avoid = 0;
    uint64_t c0[NW];
    all_mask(c0);
    dfsA(c0, 0);
    if (earlyA) p->by = 2;
    else if (!(abortA)) {
        p->by = 1; p->maxsets = leavesA;
        for (int i = 0; i < cnt; i++) {
            if (!bit_test(unA, i)) p->dead[p->dead_n++] = hv[i];
            if (bit_test(inA, i)) p->core[p->core_n++] = hv[i];
        }
    } else {
        p->by = 3; p->capped = 1;
    }
    if (p->by == 3) {
        uint64_t w[NW];
        for (int q = lo; q <= hi; q++) {
            if (in_host(q) || !((commonC[(q - lo) >> 6] >> ((q - lo) & 63)) & 1ULL)) continue;
            p->searches++;
            int found = 0;
            for (int s = 0; s < 16 && !found; s++) { p->bfinds++; found = avoid_B(f, q, 0x9E3779B97F4A7C15ULL + (uint64_t) cnt * 1000003u + (uint64_t) s * 7919u + (uint64_t) q * 31u, 1, 1, w); }
            if (!found) found = avoid_A(f, q, w);
            if (found) {
                for (int r = lo; r <= hi; r++) if (!completes_pair(w, r)) bit_clr(commonC + ((r - lo) >> 6), (r - lo) & 63);
            } else {
                if (useB && avoid_B(f, q, 0, 0, 0, w)) { fprintf(stderr, "r7: search B finds a maximum free set avoiding %d where search A finds none\n", q); exit(3); }
                p->bl[p->nbl++] = q;
                bit_clr(commonC + ((q - lo) >> 6), (q - lo) & 63);
            }
        }
    } else if (p->by == 1) {
        for (int q = lo; q <= hi; q++)
            if (!in_host(q) && ((commonC[(q - lo) >> 6] >> ((q - lo) & 63)) & 1ULL)) p->bl[p->nbl++] = q;
    }
    p->seconds = now_s() - t0;
}

/* -------------------------------------------------------------------------------------------------------------- */
/* dissect                                                                                                         */
/* -------------------------------------------------------------------------------------------------------------- */
static void print_arr(const char *key, const int *a, long c) {
    printf("\"%s\":[", key);
    for (long i = 0; i < c; i++) printf("%s%d", i ? "," : "", a[i]);
    printf("],");
}

static int last_f;
static int given_f = 0;          /* option f=K of dissect: see the note of round 8 in the header */
static int no_profile = 0;       /* option noprofile: skip the blocked-set profile (the table only) */

static int dissect(const int *hv, int cnt, int nodef, int defk, double maxsec, double enumsec, int useB, int full) {
    /* 0: a record was printed; 4: the time limit for f was reached (nothing printed) */
    double t0 = now_s();
    FRes r;
    memset(&r, 0, sizeof r);
    set_host(hv, cnt);
    if (given_f > 0) {
        /* f is taken as K; no witness is searched for (the record carries an empty witness, fB = -1 and agree = -1) */
        memset(r.wit, 0, sizeof r.wit);
        r.f = given_f; r.fB = -1; r.agree = -1; r.aborted = 0; r.nodesA = 0; r.nodesB = 0;
    } else {
        exact_f(&r, 24, maxsec, useB);
    }
    if (r.aborted) return 4;
    last_f = r.f;
    if (r.fB >= 0 && !r.agree) fail("the two searches disagree on f");
    Prof p;
    if (no_profile) {
        memset(&p, 0, sizeof p);
        p.lo = 2 * hv[0] - hv[cnt - 1]; p.hi = 2 * hv[cnt - 1] - hv[0];
    } else {
        profile(&p, hv, cnt, r.f, enumsec, useB, full);
    }
    int wv[MAXN], c = 0;
    for (int i = 0; i < cnt; i++) if (bit_test(r.wit, i)) wv[c++] = hv[i];
    static int bl_def[WMAX], win[WMAX];
    static char isbl[WMAX], pick[WMAX];
    long nbd = 0, nbelow = 0, nabove = 0, fplus_n = 0, nw = 0;
    for (int q = p.lo; q <= p.hi; q++) if (!in_host(q)) { win[nw] = q; isbl[nw] = 0; nw++; }
    for (long b = 0; b < p.nbl; b++) for (long w = 0; w < nw; w++) if (win[w] == p.bl[b]) { isbl[w] = 1; break; }
    if (!nodef) {
        long others = nw - p.nbl, nb = p.nbl < defk ? p.nbl : defk, no = others < defk ? others : defk, chosen = 0, taken_b = 0;
        memset(pick, 0, (size_t) nw);
        for (long w = 0; w < nw && taken_b < nb; w++) if (isbl[w]) { pick[w] = 1; taken_b++; }
        uint64_t st = 0x5DEECE66DULL ^ (uint64_t) cnt;
        while (chosen < no && others > chosen) {
            long w = (long) (lcg(&st) % (uint64_t) nw);
            if (!pick[w] && !isbl[w]) { pick[w] = 1; chosen++; }
        }
        for (long w = 0; w < nw; w++) {
            if (!pick[w]) continue;
            int q = win[w], h2[MAXN], m = 0, placed = 0;
            for (int i = 0; i < cnt; i++) {
                while (!placed && hv[i] > q) { h2[m++] = q; placed = 1; }
                h2[m++] = hv[i];
            }
            if (!placed) h2[m++] = q;
            set_host(h2, m);
            FRes r2;
            memset(&r2, 0, sizeof r2);
            exact_f(&r2, 8, maxsec, 1);
            if (r2.aborted) fail("time limit in the definition scan");
            fplus_n++;
            if (r2.f == r.f) bl_def[nbd++] = q;
            else if (r2.f == r.f + 1) nabove++;
            else nbelow++;
        }
    }
    printf("{\"host\":[");
    for (int i = 0; i < cnt; i++) printf("%s%d", i ? "," : "", hv[i]);
    printf("],\"N\":%d,\"f\":%d,", cnt, r.f); print_arr("witness", wv, c);
    printf("\"fB\":%d,\"agree\":%d,", r.fB, r.agree);
    printf("\"maxsets\":%lld,\"by\":%d,\"capped\":%d,\"searches\":%ld,\"bfinds\":%ld,", p.maxsets, p.by, p.capped, p.searches, p.bfinds);
    print_arr("dead", p.dead, p.dead_n); print_arr("core", p.core, p.core_n);
    printf("\"window_n\":%ld,", nw); print_arr("blocked_list", p.bl, p.nbl);
    printf("\"blocked_def_n\":%ld,", nodef ? -1L : nbd); print_arr("blocked_def", bl_def, nodef ? -1L : nbd);
    printf("\"fplus_n\":%ld,\"fplus_below\":%ld,\"fplus_above\":%ld,", fplus_n, nbelow, nabove);
    printf("\"nodesA\":%lld,\"nodesB\":%lld,\"profile_seconds\":%.3f,\"seconds\":%.3f}\n", r.nodesA, r.nodesB, p.seconds, now_s() - t0);
    return 0;
}

static int parse_line(char *s, int *hv, int *nodef, int *defk, double *maxsec, double *enumsec, int *useB, int *full) {
    int c = -1;
    for (char *w = strtok(s, " \t\r\n"); w; w = strtok(NULL, " \t\r\n")) {
        if (!strcmp(w, "nodef")) { *nodef = 1; continue; }
        if (!strncmp(w, "defk=", 5)) { *defk = atoi(w + 5); continue; }
        if (!strncmp(w, "maxsec=", 7)) { *maxsec = atof(w + 7); continue; }
        if (!strncmp(w, "enumsec=", 8)) { *enumsec = atof(w + 8); continue; }
        if (!strcmp(w, "Aonly")) { *useB = 0; continue; }
        if (!strcmp(w, "Bboth")) { *useB = 1; continue; }
        if (!strcmp(w, "full")) { *full = 1; continue; }
        if (c >= 0) return -1;
        int cnt = 0;
        for (char *tok = strtok(w, ","); tok; tok = strtok(NULL, ",")) {
            if (cnt >= MAXN - 1) return -1;
            char *end;
            long v = strtol(tok, &end, 10);
            if (end == tok || *end || v < VLO || v > VHI) return -1;   /* integers only */
            hv[cnt++] = (int) v;
        }
        for (int i = 1; i < cnt; i++) if (hv[i] <= hv[i - 1]) return -1;
        c = cnt;
    }
    return c;
}

/* -------------------------------------------------------------------------------------------------------------- */
/* sample (heuristic; round 8)                                                                                   */
/* -------------------------------------------------------------------------------------------------------------- */
#define SMAX 200000
static uint64_t ssets[SMAX][NW];

/* completion with limited backtracking: `need` further elements of order[from..n) addable to the chosen set m; at most
 * *budget nodes; the first completion is returned (m is modified) */
static int dfs_comp(uint64_t *m, int need, const int *order, int from, long *budget) {
    if (need == 0) return 1;
    if (--*budget < 0) return 0;
    for (int t = from; t < n; t++) {
        int i = order[t];
        if (bit_test(m, i) || conflicts_any(i, m)) continue;
        bit_set(m, i);
        if (dfs_comp(m, need - 1, order, t + 1, budget)) return 1;
        bit_clr(m, i);
        if (*budget < 0) return 0;
    }
    return 0;
}

static int greedy_from(const uint64_t *start, const int *order, int k, uint64_t *out) {
    uint64_t m[NW];
    memcpy(m, start, sizeof m);
    int c = popc(m);
    for (int t = 0; t < n && c < k; t++) {
        int i = order[t];
        if (bit_test(m, i)) continue;
        if (!conflicts_any(i, m)) { bit_set(m, i); c++; }
    }
    memcpy(out, m, sizeof m);
    return c;
}

static int sample_cmd(int K, long tries, uint64_t seed) {
    char line[16384];
    int hv[MAXN];
    static int order[MAXN];
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        int nodef = 0, defk = 4, useB = 1, full = 0;
        double maxsec = 0, enumsec = 0;
        int c = parse_line(line, hv, &nodef, &defk, &maxsec, &enumsec, &useB, &full);
        if (c <= 0) fail("bad host line");
        set_host(hv, c);
        if (K < 1 || K > n) fail("bad K for sample");
        int ns = 0;
        uint64_t st = seed;
        for (int i = 0; i < n; i++) order[i] = i;
        for (long t = 0; t < tries; t++) {
            uint64_t m[NW] = {0, 0, 0};
            if (ns > 0 && (t & 1)) {
                int b = (int) (lcg(&st) % (uint64_t) ns), d = 1 + (int) (lcg(&st) % 5);
                memcpy(m, ssets[b], sizeof m);
                for (int e = 0; e < d && popc(m) > 0; e++) {          /* drop d random elements */
                    int pick = (int) (lcg(&st) % (uint64_t) popc(m)), seen = 0;
                    for (int i = 0; i < n; i++) if (bit_test(m, i) && seen++ == pick) { bit_clr(m, i); break; }
                }
            }
            for (int i = n - 1; i > 0; i--) { int j = (int) (lcg(&st) % (uint64_t) (i + 1)), tmp = order[i]; order[i] = order[j]; order[j] = tmp; }
            uint64_t m2[NW] = {0, 0, 0};
            if (greedy_from(m, order, K, m2) != K) {
                long budget = 3000;                            /* then a completion with limited backtracking */
                memcpy(m2, m, sizeof m2);
                if (!dfs_comp(m2, K - popc(m2), order, 0, &budget)) continue;
            }
            if (!is_free_mask(m2) || popc(m2) != K) fail("internal error: a sampled set is not free of size K");
            int dup = 0;
            for (int q = 0; q < ns && !dup; q++) if (!memcmp(ssets[q], m2, sizeof m2)) dup = 1;
            if (!dup && ns < SMAX) memcpy(ssets[ns++], m2, sizeof m2);
        }
        hstr_line(hv, c);
        printf("\n");
        for (int q = 0; q < ns; q++) {
            for (int i = 0, first = 1; i < n; i++) if (bit_test(ssets[q], i)) { printf(first ? "%d" : ",%d", hv[i]); first = 0; }
            printf("\n");
        }
        printf("\n");
        fflush(stdout);
    }
    return 0;
}

/* -------------------------------------------------------------------------------------------------------------- */
/* search                                                                                                         */
/* -------------------------------------------------------------------------------------------------------------- */
static int gcd(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

#define POOLMAX 4096
static uint64_t pool[POOLMAX][NW];
static int npool;

static int rand_free_B(int k, uint64_t seed, uint64_t *w) {
    /* search B in first-leaf mode with seeded random edge scans on the current host: a free set of at least k elements
     * (cut down to the k smallest), or 0 */
    nsb = 0; memset(curB, 0, sizeof curB); memset(bestB, 0, sizeof bestB);
    Mask U0;
    all_mask(U0);
    have_avoid = 0;
    bestcB = k - 1; nodesB = 0; abortB = 0; doneB = 0; stopB = 1; randomB = 1; rstB = seed; budgetB = now_s() + 1e9;
    dfsB(U0, 0);
    if (!doneB) return 0;
    int c = 0;
    for (int t = 0; t < NW; t++) w[t] = 0;
    for (int i = 0; i < n && c < k; i++) if (bit_test(bestB, i)) { bit_set(w, i); c++; }
    if (c != k || !is_free_mask(w)) { fprintf(stderr, "r7: internal error: set of search B is not free of size k\n"); exit(3); }
    return 1;
}

static int search_cmd(int N, int L, int T, const char *out, const char *r3file, int restarts) {
    double t0 = now_s();
    if (N < 2 || N > 63 || L <= N || T >= N || T < 1 || L > 160) fail("bad N, L or T (2 <= N <= 63, N < L <= 160, 1 <= T < N)");
    if (r3file && *r3file) {
        FILE *fr = fopen(r3file, "r");
        if (!fr) { perror("r3 file"); return 2; }
        Rn = 0;
        while (Rn < 10000 && fscanf(fr, "%d", &Rtab[Rn]) == 1) Rn++;
        fclose(fr);
        if (Rn < L) fail("the table R3 does not reach the box");
    }
    int width = N <= 20 ? 5 : (N + 3) / 4;
    FILE *fh = fopen(out, "w");
    if (!fh) { perror("open"); return 2; }
    setvbuf(fh, NULL, _IOFBF, 1 << 20);
    static char obuf[1 << 22];
    long opos = 0;
    int idxs[MAXN], hv[MAXN];
    for (int i = 0; i < N - 1; i++) idxs[i] = 1 + i;
    long long hosts = 0, skipped = 0, witn = 0, dfs_used = 0, defc = 0, disagree = 0, pool_hits = 0, greedy_hits = 0, seeded = 0;
    double dfs_seconds = 0;
    long long b_hits = 0;
    npool = 0;
    int k = T + 1;
    uint64_t wit[NW];
    uint64_t holes[NW];
    /* the pool: free k-sets of the box universe [0,L) as value masks.  Seeded with distinct sets from search B in
     * first-leaf mode with seeded random edge scans; a pooled set is a witness for a host iff it avoids every hole. */
    {
        int uni[MAXN];
        for (int v = 0; v < L; v++) uni[v] = v;
        set_host(uni, L);
        for (int t = 0; t < 8 * POOLMAX && seeded < 64; t++) {
            uint64_t wv[NW];
            if (!rand_free_B(k, 0x27D4EB2F165667C5ULL + (uint64_t) L * 1000003u + (uint64_t) t * 7919u + (uint64_t) k * 31u, wv)) break;
            int dup = 0;
            for (int q = 0; q < npool && !dup; q++) if (!memcmp(pool[q], wv, sizeof wv)) dup = 1;
            if (dup) continue;
            memcpy(pool[npool++], wv, sizeof wv);
            seeded++;
        }
        /* then the pool grows by perturbation: a pooled set loses one to three elements and is completed greedily in a
         * seeded random order of the universe */
        {
            static int ch[MAXN], order[MAXN];
            static uint64_t um[NW];
            uint64_t st = 0x27D4EB2F165667C5ULL ^ (uint64_t) L * 31u ^ (uint64_t) k * 1000003u;
            for (long t = 0; t < 200L * POOLMAX && seeded < POOLMAX; t++) {
                int base = (int) (lcg(&st) % (uint64_t) npool), cch = 0;
                for (int q = 0; q < NW; q++) um[q] = 0;
                for (int v = 0; v < L; v++) if (bit_test(pool[base], v)) { ch[cch++] = v; bit_set(um, v); }
                int drop = 1 + (int) (lcg(&st) % 3);
                for (int d = 0; d < drop && cch > 0; d++) {
                    int j = (int) (lcg(&st) % (uint64_t) cch);
                    bit_clr(um, ch[j]); ch[j] = ch[--cch];
                }
                for (int v = 0; v < L; v++) order[v] = v;
                for (int v = L - 1; v > 0; v--) { int j = (int) (lcg(&st) % (uint64_t) (v + 1)), tmp = order[v]; order[v] = order[j]; order[j] = tmp; }
                for (int t2 = 0; t2 < L && cch < k; t2++) {
                    int v = order[t2], bad = 0;
                    for (int j = 0; j < cch && !bad; j++) {
                        int x = ch[j], y;
                        if (!((x + v) & 1) && bit_test(um, (x + v) / 2)) bad = 1;
                        y = 2 * x - v; if (y >= 0 && y < L && bit_test(um, y)) bad = 1;
                        y = 2 * v - x; if (y >= 0 && y < L && bit_test(um, y)) bad = 1;
                    }
                    if (!bad) { ch[cch++] = v; bit_set(um, v); }
                }
                if (cch != k) continue;
                int dup = 0;
                for (int q = 0; q < npool && !dup; q++) if (!memcmp(pool[q], um, sizeof um)) dup = 1;
                if (dup) continue;
                memcpy(pool[npool++], um, sizeof um);
                seeded++;
            }
        }
        set_host(uni, L);                                      /* every pooled set against the definition (universe: index = value) */
        for (int q = 0; q < npool; q++) if (!is_free_mask(pool[q]) || popc(pool[q]) != k) { fprintf(stderr, "r7: internal error: pooled set invalid\n"); exit(3); }
    }
    for (;;) {
        hosts++;
        hv[0] = 0;
        for (int i = 0; i < N - 1; i++) hv[i + 1] = idxs[i];
        int g = 0;
        for (int i = 0; i < N; i++) g = g ? gcd(g, hv[i]) : hv[i];
        if (g > 1) { obuf[opos++] = 'S'; skipped++; }
        else {
            set_host(hv, N);
            uint64_t full[NW], vm[NW], wv[NW];
            for (int t = 0; t < NW; t++) { full[t] = 0; vm[t] = 0; }
            for (int v = 0; v < L; v++) bit_set(full, v);
            for (int i = 0; i < n; i++) bit_set(vm, hv[i]);
            for (int t = 0; t < NW; t++) holes[t] = full[t] & ~vm[t];
            int found = 0, order[MAXN];
            for (int q = 0; q < npool && !found; q++) {           /* a free k-set of the box universe that avoids the holes */
                if (!(pool[q][0] & holes[0]) && !(pool[q][1] & holes[1]) && !(pool[q][2] & holes[2])) {
                    for (int t = 0; t < NW; t++) wit[t] = 0;
                    for (int v = 0; v < L; v++) if (bit_test(pool[q], v)) bit_set(wit, host_index(v));
                    /* the entry was validated against the definition when it entered the pool and it avoids every hole */
                    if (popc(wit) != k) { fprintf(stderr, "r7: internal error: pooled witness invalid\n"); exit(3); }
                    if (q > 0) { uint64_t tmp[NW]; memcpy(tmp, pool[q], sizeof tmp); memcpy(pool[q], pool[q - 1], sizeof tmp); memcpy(pool[q - 1], tmp, sizeof tmp); }
                    found = 1; pool_hits++;
                }
            }
            for (int pass = 0; pass < 2 && !found; pass++) {
                for (int i = 0; i < n; i++) order[i] = pass ? n - 1 - i : i;
                if (greedy(order, k, wit) == k) {
                    if (!is_free_mask(wit)) { fprintf(stderr, "r7: internal error: greedy witness not free\n"); exit(3); }
                    found = 1; greedy_hits++;
                }
            }
            if (!found) {
                uint64_t st = 0x9E3779B97F4A7C15ULL + (uint64_t) hosts * 7919u;
                for (int r = 0; r < restarts && !found; r++) {
                    for (int i = 0; i < n; i++) order[i] = i;
                    for (int i = n - 1; i > 0; i--) { int j = (int) (lcg(&st) % (uint64_t) (i + 1)), t = order[i]; order[i] = order[j]; order[j] = t; }
                    if (greedy(order, k, wit) == k) {
                        if (!is_free_mask(wit)) { fprintf(stderr, "r7: internal error: greedy witness not free\n"); exit(3); }
                        found = 1; greedy_hits++;
                    }
                }
            }
            if (!found) {                                         /* search B from seeded random starts, then the complete search A */
                double td = now_s();
                for (int r = 0; r < 6 && !found; r++) {
                    if (rand_free_B(k, 0xA24BAED4963EE407ULL + (uint64_t) hosts * 7919u + (uint64_t) r * 104729u, wit)) { found = 1; b_hits++; }
                }
                if (!found) {
                    dfs_used++;
                    if (exists_free(k, wit, 0)) { found = 1; if (!is_free_mask(wit) || popc(wit) != k) { fprintf(stderr, "r7: internal error: witness\n"); exit(3); } }
                }
                dfs_seconds += now_s() - td;
            }
            if (found) {
                witn++;
                for (int t = 0; t < NW; t++) wv[t] = 0;
                for (int i = 0; i < n; i++) if (bit_test(wit, i)) bit_set(wv, hv[i]);
                obuf[opos++] = 'W';
                for (int d = width - 1; d >= 0; d--) obuf[opos++] = "0123456789abcdef"[(wit[0] >> (4 * d)) & 15];
                if (npool < POOLMAX) memcpy(pool[npool++], wv, sizeof wv);   /* else: the pool stays as seeded */
            } else {
                FRes r;
                memset(&r, 0, sizeof r);
                exact_f(&r, 8, 1e9, 1);
                if (r.f != r.fB) disagree++;
                if (r.f > T || r.f + 1 < k) { fprintf(stderr, "r7: internal error: deficient host has f = %d at target %d\n", r.f, T); exit(3); }
                obuf[opos++] = 'D';
                defc++;
                printf("D %d %d", r.f, r.fB); for (int i = 0; i < N; i++) printf(" %d", hv[i]); printf("\n");
            }
        }
        if (opos + 64 > (long) sizeof obuf) { fwrite(obuf, 1, (size_t) opos, fh); opos = 0; }
        int i = N - 2;
        while (i >= 0 && idxs[i] == L - 1 - (N - 2 - i)) i--;
        if (i < 0) break;
        idxs[i]++;
        for (int j = i + 1; j < N - 1; j++) idxs[j] = idxs[j - 1] + 1;
    }
    fwrite(obuf, 1, (size_t) opos, fh);
    fclose(fh);
    printf("SUMMARY {\"N\":%d,\"L\":%d,\"t\":%d,\"k\":%d,\"width\":%d,\"hosts\":%lld,\"skipped\":%lld,\"witnesses\":%lld,\"dfs_used\":%lld,"
           "\"pool_hits\":%lld,\"greedy_hits\":%lld,\"pool_seeded\":%lld,\"b_hits\":%lld,\"deficient\":%lld,\"disagree\":%lld,\"table_entries\":%d,"
           "\"dfs_seconds\":%.3f,\"seconds\":%.3f,\"out\":\"%s\"}\n",
           N, L, T, k, width, hosts, skipped, witn, dfs_used, pool_hits, greedy_hits, seeded, b_hits, defc, disagree, Rn, dfs_seconds, now_s() - t0, out);
    return 0;
}

/* -------------------------------------------------------------------------------------------------------------- */
/* chains of blocked extensions                                                                                   */
/* -------------------------------------------------------------------------------------------------------------- */
#define HBITS 22
static int16_t *keys[1 << HBITS];
static int klen[1 << HBITS];

static unsigned hashbytes(const int16_t *k, int len) {
    unsigned long h = 1469598103934665603UL;
    const unsigned char *p = (const unsigned char *) k;
    for (long i = 0; i < 2L * len; i++) { h ^= p[i]; h *= 1099511628211UL; }
    return (unsigned) (h >> 40);
}

static int seen_add(const int *h, int cnt) {
    int16_t k[MAXN];
    for (int i = 0; i < cnt; i++) k[i] = (int16_t) h[i];
    unsigned pos = hashbytes(k, cnt) & ((1u << HBITS) - 1);
    for (;;) {
        if (!keys[pos]) { keys[pos] = malloc(sizeof(int16_t) * (size_t) cnt); memcpy(keys[pos], k, sizeof(int16_t) * (size_t) cnt); klen[pos] = cnt; return 1; }
        if (klen[pos] == cnt && !memcmp(keys[pos], k, sizeof(int16_t) * (size_t) cnt)) return 0;
        pos = (pos + 1) & ((1u << HBITS) - 1);
    }
}

typedef struct { int *h; int cnt; int *bl; long nbl; int f; } HostRec;

static int blocked_list(const int *h, int m, int *bl, long *nbl, int useB) {
    /* f of the host and its blocked set (both searches when useB) */
    set_host(h, m);
    FRes r;
    memset(&r, 0, sizeof r);
    exact_f(&r, useB ? 16 : 24, 1e9, useB);
    if (useB && !r.agree) { fprintf(stderr, "r7: the searches disagree on a chain host\n"); return -1; }
    Prof p;
    profile(&p, h, m, r.f, 2.0, useB, 0);                       /* early exit allowed; the blocked set is exact in every case */
    if (p.by == 0) { fprintf(stderr, "r7: internal error: chain profile\n"); return -2; }
    *nbl = p.nbl;
    for (long b = 0; b < p.nbl; b++) bl[b] = p.bl[b];
    return r.f;
}

static int chain_cmd(const char *r3file, long cap, double budget, int useB, char **hosts, int nhosts) {
    static int R[10000];
    int nr = 0;
    FILE *fr = fopen(r3file, "r");
    if (!fr) { perror("r3 file"); return 2; }
    while (nr < 10000 && fscanf(fr, "%d", &R[nr]) == 1) nr++;
    fclose(fr);
    for (int i = 0; i < nr; i++) Rtab[i] = R[i];
    Rn = nr;
    double t0 = now_s();
    HostRec *level = malloc(sizeof(HostRec) * (size_t) nhosts);
    int nl = nhosts;
    for (int i = 0; i < nhosts; i++) {
        int hv[MAXN], c = 0;
        for (char *tok = strtok(hosts[i], ","); tok; tok = strtok(NULL, ",")) hv[c++] = atoi(tok);
        level[i].h = malloc(sizeof(int) * (size_t) c); memcpy(level[i].h, hv, sizeof(int) * (size_t) c); level[i].cnt = c;
        level[i].bl = malloc(sizeof(int) * WMAX);
        seen_add(hv, c);
        level[i].f = blocked_list(hv, c, level[i].bl, &level[i].nbl, useB);
        if (level[i].f < 0) return 3;
    }
    int f0 = level[0].f;
    long done = 0;
    int maxlag = -100, unfinished = 0;
    long lag_hist[8] = {0};
    static long tot[600], nblk[600], pts[600];
    int nlv = 0, rootN = nhosts ? level[0].cnt : 0;
    printf("{\"chain_roots\":%d,\"f0\":%d,\"useB\":%d,\"root_N\":%d,\"levels\":[", nhosts, f0, useB, rootN);
    for (int lvl = 0; nl > 0 && lvl < 600; lvl++) {
        long nblocked = 0, npts = 0;
        for (int i = 0; i < nl; i++) { if (level[i].nbl) nblocked++; npts += level[i].nbl; }
        tot[lvl] = nl; nblk[lvl] = nblocked; pts[lvl] = npts;
        nlv = lvl + 1;
        if (nblocked == 0) break;
        if (done >= cap || now_s() - t0 > budget) { unfinished = 1; break; }
        HostRec *next = malloc(sizeof(HostRec) * (size_t) (npts + 1));
        int nn = 0, stop = 0;
        for (int i = 0; i < nl && !stop; i++) {
            for (long b = 0; b < level[i].nbl; b++) {
                if (done >= cap || now_s() - t0 > budget) { stop = 1; break; }
                int q = level[i].bl[b], c = level[i].cnt, h2[MAXN], m = 0, pl = 0;
                for (int t = 0; t < c; t++) { while (!pl && level[i].h[t] > q) { h2[m++] = q; pl = 1; } h2[m++] = level[i].h[t]; }
                if (!pl) h2[m++] = q;
                if (!seen_add(h2, m)) continue;
                done++;
                next[nn].h = malloc(sizeof(int) * (size_t) m); memcpy(next[nn].h, h2, sizeof(int) * (size_t) m); next[nn].cnt = m;
                next[nn].bl = malloc(sizeof(int) * WMAX);
                int f = blocked_list(h2, m, next[nn].bl, &next[nn].nbl, useB);
                if (f < 0) { free(next[nn].bl); free(next[nn].h); return 3; }
                next[nn].f = f;
                if (f != f0) { fprintf(stderr, "r7: internal error: f changed along a blocked chain (%d vs %d)\n", f, f0); return 3; }
                int lag = (m < nr) ? R[m] - f : -999;
                if (lag > maxlag) maxlag = lag;
                if (lag >= 0 && lag < 8) lag_hist[lag]++;
                if (lag >= 2) {
                    printf("],\"LAG2_HOST\":[");
                    for (int t = 0; t < m; t++) printf("%s%d", t ? "," : "", h2[t]);
                    printf("],\"f\":%d}\n", f);
                    return 0;
                }
                if (next[nn].nbl) nn++; else free(next[nn].bl);
            }
        }
        if (stop) { unfinished = 1; nl = 0; break; }
        level = next; nl = nn;
    }
    if (nl > 0 && nlv > 0 && nblk[nlv - 1] > 0) unfinished = 1;     /* the loop ended by the cap or the budget */
    printf("],\"dissections\":%ld,\"max_lag\":%d,\"lag_hist\":[", done, maxlag);
    for (int k = 0; k < 8; k++) printf("%s%ld", k ? "," : "", lag_hist[k]);
    printf("],\"levels_detail\":[");
    for (int k = 0; k < nlv; k++) printf("%s{\"N\":%d,\"hosts\":%ld,\"blocked_hosts\":%ld,\"blocked_points\":%ld}", k ? "," : "", rootN + k, tot[k], nblk[k], pts[k]);
    printf("],\"unfinished\":%d,\"seconds\":%.3f}\n", unfinished, now_s() - t0);
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && !strcmp(argv[1], "sample") && argc >= 5) {
        return sample_cmd(atoi(argv[2]), atol(argv[3]), strtoull(argv[4], NULL, 10));
    }
    if (argc >= 2 && !strcmp(argv[1], "search") && argc >= 7) {
        int restarts = argc >= 8 ? atoi(argv[7]) : 6;
        return search_cmd(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), argv[5], argv[6], restarts);
    }
    if (argc >= 2 && !strcmp(argv[1], "r3") && argc >= 4) {
        int nodef = 0, defk = 4, useB = 1, full = 0;
        double maxsec = 120.0, enumsec = 0.0;
        for (int i = 4; i < argc; i++) {
            if (!strcmp(argv[i], "nodef")) nodef = 1;
            else if (!strncmp(argv[i], "defk=", 5)) defk = atoi(argv[i] + 5);
            else if (!strncmp(argv[i], "maxsec=", 7)) maxsec = atof(argv[i] + 7);
            else if (!strncmp(argv[i], "enumsec=", 8)) enumsec = atof(argv[i] + 8);
            else if (!strcmp(argv[i], "Aonly")) useB = 0;
            else if (!strcmp(argv[i], "Bboth")) useB = 1;
            else if (!strcmp(argv[i], "full")) full = 1;
            else if (!strcmp(argv[i], "noprofile")) no_profile = 1;
            else fail("unknown option");
        }
        int a = atoi(argv[2]), b = atoi(argv[3]), hv[MAXN];
        Rn = 0;
        for (int N = 1; N <= b; N++) {
            for (int i = 0; i < N; i++) hv[i] = i;
            int st = 0;
            if (N >= a) st = dissect(hv, N, nodef, defk, maxsec, enumsec, useB, full);
            else {                                              /* the table below a: R3 by both searches only */
                set_host(hv, N);
                FRes r;
                memset(&r, 0, sizeof r);
                exact_f(&r, 8, maxsec, 1);
                if (!r.agree) { fprintf(stderr, "r7: the searches disagree on [0,%d)\n", N); return 3; }
                Rtab[N] = r.f;
            }
            if (st == 4) { printf("{\"aborted_at\":%d}\n", N); fflush(stdout); return 4; }   /* the table stops here */
            if (N >= a) { Rtab[N] = last_f; }
            Rn = N + 1;
            fflush(stdout);
        }
        return 0;
    }
    if (argc >= 2 && !strcmp(argv[1], "dissect")) {
        char line[16384];
        int hv[MAXN];
        int nodef0 = 0, defk0 = 4, useB0 = 1, full0 = 0;
        double maxsec0 = 120.0, enumsec0 = 0.0;
        int first = 2;
        if (argc >= 3 && !strncmp(argv[2], "r3file=", 7)) {
            FILE *fr = fopen(argv[2] + 7, "r");
            if (!fr) { perror("r3file"); return 2; }
            Rn = 0;
            while (Rn < 10000 && fscanf(fr, "%d", &Rtab[Rn]) == 1) Rn++;
            fclose(fr);
            first = 3;
        }
        for (int i = first; i < argc; i++) {
            if (!strcmp(argv[i], "nodef")) nodef0 = 1;
            else if (!strncmp(argv[i], "defk=", 5)) defk0 = atoi(argv[i] + 5);
            else if (!strncmp(argv[i], "maxsec=", 7)) maxsec0 = atof(argv[i] + 7);
            else if (!strncmp(argv[i], "enumsec=", 8)) enumsec0 = atof(argv[i] + 8);
            else if (!strcmp(argv[i], "Aonly")) useB0 = 0;
            else if (!strcmp(argv[i], "Bboth")) useB0 = 1;
            else if (!strcmp(argv[i], "full")) full0 = 1;
            else if (!strncmp(argv[i], "f=", 2)) given_f = atoi(argv[i] + 2);
            else if (!strcmp(argv[i], "noprofile")) no_profile = 1;
            else fail("unknown option");
        }
        if (given_f && (given_f < 1 || given_f > MAXN - 1)) fail("bad f=K");
        while (fgets(line, sizeof line, stdin)) {
            if (line[0] == '#' || line[0] == '\n') continue;
            int nodef = nodef0, defk = defk0, useB = useB0, full = full0;
            double maxsec = maxsec0, enumsec = enumsec0;
            int c = parse_line(line, hv, &nodef, &defk, &maxsec, &enumsec, &useB, &full);
            if (c <= 0) fail("bad host line");
            if (dissect(hv, c, nodef, defk, maxsec, enumsec, useB, full) == 4) { fprintf(stderr, "r7: time limit in f\n"); return 4; }
            fflush(stdout);
        }
        return 0;
    }
    if (argc >= 6 && !strcmp(argv[1], "chain")) {
        int useB = 1, i = 5;
        for (; i < argc && argv[i][0] == '-'; i++) { if (!strcmp(argv[i], "-A")) useB = 0; else if (!strcmp(argv[i], "-B")) useB = 1; else fail("unknown chain option"); }
        if (argc - i < 1) fail("chain needs a host");
        return chain_cmd(argv[2], atol(argv[3]), atof(argv[4]), useB, argv + i, argc - i);
    }
    fprintf(stderr, "usage: r7 dissect [nodef] [defk=K] [maxsec=S] [enumsec=S] [Aonly|Bboth] [full] < lines | r7 r3 A B [options] | "
                    "r7 search N L T OUT R3FILE [restarts=R] | r7 chain R3FILE CAP BUDGET [-A|-B] HOST ...\n");
    return 1;
}
