/* r9dp.c - the suffix recursion of round 8 (r8dp.c: same definitions, same recursion) plus the two commands of round 9 of
 * the 201(ii) continuation (23 December 2026): "blocked" and "sumblock".
 *
 * Definitions.  f(A) = max |W| over W a subset of the integer set A that contains no x < y < z with x + z = 2y.
 *   A point q outside A is BLOCKED for A iff f(A u {q}) = f(A), i.e. iff no maximum free set W of A is compatible with q
 *   (W u {q} free: no pair x < z of W is completed by q, i.e. q is none of 2x - z, (x + z) / 2, 2z - x).
 *   A point q is blocked only inside the window [2 min A - max A, 2 max A - min A].
 *   An odd c is SUM-BLOCKING for A iff every maximum free set of A has a pair of sum c, i.e. no maximum free set W of A
 *   has no pair x < z with x + z = c ("avoids c").  (For a host 2A u {c} with c odd: f = max(f(A), 1 + h_c), where h_c is
 *   the size of the largest free subset of A that avoids c; so c is blocked for 2A iff c is sum-blocking for A.)
 *
 * The recursion (round 8): best[i] = f(A[i..n)); rec(from, need) is the complete search for `need` further elements of
 * A[from..n) that are free together with the chosen elements (all below A[from]); the bound `best[j] < need` stops it.
 *
 * Round 9.  After the recursion best[] is exact for every suffix, so it bounds every CONSTRAINED free set as well (a
 * constrained free set is a free set):
 *   rec_avoid(from, need, q): the same search under the constraint that no pair of the chosen elements is completed by q.
 *     At the choice of j, for every chosen x: x + j = 2q, 2j - x = q or 2x - j = q is a conflict; and the element 2q - j,
 *     when it is in the host, is blocked for the rest of the branch.  A set of size f found: q is not blocked and the set
 *     is its witness.  The search ends without one: every maximum free set completes a pair with q; q is blocked.
 *   rec_sum(from, need, c): the same under the constraint that no pair of the chosen elements has the sum c.
 * A found set settles more than one point: a maximum free set W shows every window point that it completes no pair with
 * to be unblocked, and every odd c that is not a pair sum of W to be not sum-blocking.  So the points are decided one at
 * a time and each witness settles all it can.  A first pass with a node cap leaves what it cannot decide open; a second
 * pass with a larger cap tries again; what is then still open is reported as capped, never as blocked.
 * Every set printed as a witness is validated element by element against the definition before it is printed.
 *
 * Usage:
 *   r9dp                                  lines "v1,v2,..." on stdin -> one JSON record per line (as r8dp)
 *   r9dp blocked [f=K] [cap1=N] [cap2=N] [maxsec=S] [order=asc|desc]
 *                                         per host: f by the recursion (f=K, if given, must equal it), then every window
 *                                         point decided; the record names the blocked, the capped and the unattempted
 *                                         points and, for every unblocked point, a maximum free set completing no pair
 *                                         with it
 *   r9dp sumblock [f=K] [cap1=N] [cap2=N] [maxsec=S]
 *                                         per host: f, then every odd c in [2 min + 1, 2 max - 1] decided: sum-blocking
 *                                         (no maximum free set avoids c) or not (with a witness)
 *   r9dp multisum host=FILE [cap1=N] [cap2=N] [maxsec=S]
 *                                         the base V of the reduced form is read from FILE (f by the recursion), then one
 *                                         decision per line of stdin, "k:c1,c2,...;y1,y2,..." (k = 0: f + 1 - |S|): is there
 *                                         a free k-set of V with no pair of sum in S and no element of the second list?
 *                                         (exists, with a witness; or none; or capped)
 *   r9dp selftest [N_SEEDS]               the controls of round 8 (brute force against the recursion)
 *   r9dp selftest9 [N_SEEDS]              the controls of round 9: blocked points and sum-blocking points of random small
 *                                         hosts by brute force against rec_avoid and rec_sum, the definition (f(A u {q}))
 *                                         against both, and planted wrong witnesses rejected (exit 10 on a violation)
 * Exact integer arithmetic.  Values must lie in [-5000, 5000]; hosts have 1..250 points.
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <ctype.h>
#include <time.h>

#define MAXN 256
#define VOFF 6000
#define VR 12001
#define VLO (-5000)
#define VHI 5000
#define WINMAX (3 * (VHI - VLO) + 2)
#define MAXSETS 40000

static int n;
static int val[MAXN];
static int idx[VR];
static int best_[MAXN + 1];
static int blocked_[MAXN];
static int ch[MAXN];
static int wit[MAXN], nwit;
static int16_t *refl;            /* refl[i * n + j] = index of 2 val[j] - val[i] for i < j, else -1 */
static long long nodes;
static int idx_ready = 0;

static double now_s(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static uint64_t lcg(uint64_t *st) { *st = (*st * 6364136223846793005ULL + 1442695040888963407ULL); return *st >> 33; }

static void fail(const char *msg) { fprintf(stderr, "r9dp: %s\n", msg); exit(2); }

static int free_values(const int *vs, int c) {
    for (int a = 0; a < c; a++) for (int b = 0; b < c; b++) {
        if (vs[a] == vs[b]) continue;
        for (int d = 0; d < c; d++) if (vs[a] + vs[b] == 2 * vs[d]) return 0;
    }
    return 1;
}

static void set_host(const int *vals, int cnt) {
    if (cnt < 1 || cnt > MAXN) fail("host size");
    if (!idx_ready) { memset(idx, 0xFF, sizeof idx); idx_ready = 1; }
    for (int i = 0; i < n; i++) idx[val[i] + VOFF] = -1;
    n = cnt;
    for (int i = 0; i < n; i++) {
        int v = vals[i];
        if (v < VLO || v > VHI) fail("value out of range");
        if (i && v <= vals[i - 1]) fail("host not strictly increasing");
        val[i] = v;
        idx[v + VOFF] = (int16_t) i;
    }
    free(refl);
    refl = malloc(sizeof(int16_t) * (size_t) n * (size_t) n);
    if (!refl) fail("out of memory");
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) {
        int r = -1;
        if (i < j) { int z = 2 * val[j] - val[i]; if (z >= VLO && z <= VHI) r = idx[z + VOFF]; }
        refl[(long) i * n + j] = (int16_t) r;
    }
}

static int rec(int from, int need, int d) {
    if (need == 0) return 1;
    for (int j = from; j + need <= n; j++) {
        if (best_[j] < need) return 0;
        if (blocked_[j]) continue;
        nodes++;
        for (int t = 0; t < d; t++) { int r = refl[(long) ch[t] * n + j]; if (r >= 0) blocked_[r]++; }
        ch[d] = j;
        int ok = rec(j + 1, need - 1, d + 1);
        if (ok) return 1;
        for (int t = 0; t < d; t++) { int r = refl[(long) ch[t] * n + j]; if (r >= 0) blocked_[r]--; }
    }
    return 0;
}

static int alpha(void) {
    best_[n] = 0;
    nwit = 0;
    for (int i = n - 1; i >= 0; i--) {
        memset(blocked_, 0, sizeof(int) * (size_t) n);
        ch[0] = i;
        int up = rec(i + 1, best_[i + 1], 1);
        best_[i] = best_[i + 1] + up;
        if (up) {
            nwit = best_[i];
            for (int t = 0; t < nwit; t++) wit[t] = val[ch[t]];
        }
    }
    return best_[0];
}

/* -------------------------------------------------------------------------------------------------------------- */
/* round 9: the constrained searches under the bound of the recursion                                              */
/* -------------------------------------------------------------------------------------------------------------- */
static long long cap_nodes = -1;      /* per search; < 0: none */
static int aborted_ = 0;

static int rec_avoid(int from, int need, int d, int q) {
    if (need == 0) return 1;
    for (int j = from; j + need <= n; j++) {
        if (best_[j] < need) return 0;
        if (blocked_[j]) continue;
        nodes++;
        if (cap_nodes >= 0 && nodes > cap_nodes) { aborted_ = 1; return 0; }
        int vj = val[j], conflict = 0, rq = -1, z = 2 * q - vj;
        for (int t = 0; t < d; t++) { int x = val[ch[t]]; if (x + vj == 2 * q || 2 * vj - x == q || 2 * x - vj == q) { conflict = 1; break; } }
        if (conflict) continue;
        if (z >= VLO && z <= VHI) rq = idx[z + VOFF];
        for (int t = 0; t < d; t++) { int r = refl[(long) ch[t] * n + j]; if (r >= 0) blocked_[r]++; }
        if (rq >= 0) blocked_[rq]++;
        ch[d] = j;
        int ok = rec_avoid(j + 1, need - 1, d + 1, q);
        if (ok) return 1;
        for (int t = 0; t < d; t++) { int r = refl[(long) ch[t] * n + j]; if (r >= 0) blocked_[r]--; }
        if (rq >= 0) blocked_[rq]--;
        if (aborted_) return 0;
    }
    return 0;
}

static int rec_sum(int from, int need, int d, int c) {
    if (need == 0) return 1;
    for (int j = from; j + need <= n; j++) {
        if (best_[j] < need) return 0;
        if (blocked_[j]) continue;
        nodes++;
        if (cap_nodes >= 0 && nodes > cap_nodes) { aborted_ = 1; return 0; }
        int vj = val[j], conflict = 0, rq = -1, z = c - vj;
        for (int t = 0; t < d; t++) if (val[ch[t]] + vj == c) { conflict = 1; break; }
        if (conflict) continue;
        if (z >= VLO && z <= VHI) rq = idx[z + VOFF];
        for (int t = 0; t < d; t++) { int r = refl[(long) ch[t] * n + j]; if (r >= 0) blocked_[r]++; }
        if (rq >= 0) blocked_[rq]++;
        ch[d] = j;
        int ok = rec_sum(j + 1, need - 1, d + 1, c);
        if (ok) return 1;
        for (int t = 0; t < d; t++) { int r = refl[(long) ch[t] * n + j]; if (r >= 0) blocked_[r]--; }
        if (rq >= 0) blocked_[rq]--;
        if (aborted_) return 0;
    }
    return 0;
}

static int sums_[16], nsums_ = 0, forb_[MAXN];     /* forb_[j]: element j may not be taken */

static int rec_multi(int from, int need, int d) {
    /* the same search under the constraint that no pair of the chosen elements has a sum in sums_[0..nsums_), and that no
     * element with forb_ set is taken */
    if (need == 0) return 1;
    for (int j = from; j + need <= n; j++) {
        if (best_[j] < need) return 0;
        if (blocked_[j] || forb_[j]) continue;
        nodes++;
        if (cap_nodes >= 0 && nodes > cap_nodes) { aborted_ = 1; return 0; }
        int vj = val[j], conflict = 0, rq[16], nrq = 0;
        for (int t = 0; t < d && !conflict; t++) for (int u = 0; u < nsums_; u++) if (val[ch[t]] + vj == sums_[u]) { conflict = 1; break; }
        if (conflict) continue;
        for (int u = 0; u < nsums_; u++) { int z = sums_[u] - vj, r = -1; if (z >= VLO && z <= VHI) r = idx[z + VOFF]; if (r >= 0) rq[nrq++] = r; }
        for (int t = 0; t < d; t++) { int r = refl[(long) ch[t] * n + j]; if (r >= 0) blocked_[r]++; }
        for (int u = 0; u < nrq; u++) blocked_[rq[u]]++;
        ch[d] = j;
        int ok = rec_multi(j + 1, need - 1, d + 1);
        if (ok) return 1;
        for (int t = 0; t < d; t++) { int r = refl[(long) ch[t] * n + j]; if (r >= 0) blocked_[r]--; }
        for (int u = 0; u < nrq; u++) blocked_[rq[u]]--;
        if (aborted_) return 0;
    }
    return 0;
}

/* 1: no pair of the set is completed by q (so, a free set together with q is free) */
static int avoids_q(const int *w, int k, int q) {
    for (int a = 0; a < k; a++) for (int b = a + 1; b < k; b++) {
        int x = w[a], z = w[b];
        if (2 * x - z == q || 2 * z - x == q || x + z == 2 * q) return 0;
    }
    return 1;
}

/* 1: no pair of the set has the sum c */
static int avoids_c(const int *w, int k, int c) {
    for (int a = 0; a < k; a++) for (int b = a + 1; b < k; b++) if (w[a] + w[b] == c) return 0;
    return 1;
}

static int in_host_value(int q) { return q >= VLO && q <= VHI && idx[q + VOFF] >= 0; }

static int parse_host(char *line, int *hv) {
    int c = 0;
    for (char *tok = strtok(line, ", \t\r\n"); tok; tok = strtok(NULL, ", \t\r\n")) {
        char *end;
        long v = strtol(tok, &end, 10);
        if (end == tok || *end || v < VLO || v > VHI || c >= MAXN) return -1;
        hv[c++] = (int) v;
    }
    for (int i = 1; i < c; i++) if (hv[i] <= hv[i - 1]) return -1;
    return c;
}

/* the store of the settling sets: a new set gets an index; a set already present is found */
static int store_set(int *sets, int *nsets, int f, const int *w) {
    for (int s = 0; s < *nsets; s++) {
        int same = 1;
        for (int t = 0; t < f; t++) if (sets[(long) s * f + t] != w[t]) { same = 0; break; }
        if (same) return s;
    }
    if (*nsets >= MAXSETS) fail("too many distinct settling sets");
    int id = (*nsets)++;
    for (int t = 0; t < f; t++) sets[(long) id * f + t] = w[t];
    return id;
}

static void print_record(const int *hv, int c, int f, long long dp_nodes, double dp_seconds, const char *k1, int a1, int b1, int tested,
                         long long searches, long long found_n, long long nodes_dec, long long max_one, int nyes,
                         int nsets, const int *sets, const char *k2, int n2, const int *l2, const char *k3, int n3, const int *l3,
                         const char *k4, int n4, const int *l4, int base, int step, const int *status, int wn, double seconds) {
    printf("{\"host\":[");
    for (int i = 0; i < c; i++) printf("%s%d", i ? "," : "", hv[i]);
    printf("],\"N\":%d,\"f\":%d,\"dp_nodes\":%lld,\"dp_seconds\":%.3f,", c, f, dp_nodes, dp_seconds);
    printf("\"%s\":[%d,%d],\"tested_n\":%d,\"searches\":%lld,\"found\":%lld,\"dec_nodes\":%lld,\"max_nodes_one\":%lld,", k1, a1, b1, tested, searches, found_n, nodes_dec, max_one);
    printf("\"%s\":%d,\"%s_n\":%d,\"%s\":[", "unblocked", nyes, k2, n2, k2);
    for (int i = 0; i < n2; i++) printf("%s%d", i ? "," : "", l2[i]);
    printf("],\"%s_n\":%d,\"%s\":[", k3, n3, k3);
    for (int i = 0; i < n3; i++) printf("%s%d", i ? "," : "", l3[i]);
    printf("],\"%s_n\":%d,\"%s\":[", k4, n4, k4);
    for (int i = 0; i < n4; i++) printf("%s%d", i ? "," : "", l4[i]);
    printf("],\"complete\":%d,\"sets\":[", n3 == 0 && n4 == 0);
    for (int s = 0; s < nsets; s++) {
        printf("%s[", s ? "," : "");
        for (int t = 0; t < f; t++) printf("%s%d", t ? "," : "", sets[(long) s * f + t]);
        printf("]");
    }
    printf("],\"settled\":[");
    int first = 1;
    for (int r = 0; r < wn; r++) if (status[r] >= 0) { printf("%s[%d,%d]", first ? "" : ",", base + step * r, status[r]); first = 0; }
    printf("],\"seconds\":%.3f}\n", seconds);
    fflush(stdout);
}

static int blocked_cmd(int given_f, long long cap1, long long cap2, double maxsec, int desc) {
    char line[65536];
    int hv[MAXN];
    static int sets[MAXN * MAXSETS];
    static int status[WINMAX], l2[WINMAX], l3[WINMAX], l4[WINMAX];
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        int c = parse_host(line, hv);
        if (c <= 0) fail("bad host line");
        double t0 = now_s();
        set_host(hv, c);
        nodes = 0;
        int f = alpha();
        long long dp_nodes = nodes;
        double dp_seconds = now_s() - t0;
        if (given_f > 0 && given_f != f) fail("the given f is not the value of the recursion");
        int lo = 2 * val[0] - val[n - 1], hi = 2 * val[n - 1] - val[0], wn = hi - lo + 1;
        if (wn > WINMAX) fail("window too large");
        for (int r = 0; r < wn; r++) status[r] = -3;                 /* -3 open, -2 blocked, -1 capped, -4 capped in the running pass, >= 0 settled by set */
        int nsets = 0, nwin = 0;
        for (int q = lo; q <= hi; q++) if (!in_host_value(q)) nwin++;
        /* the witness of the recursion is a maximum free set: it settles every point it completes no pair with */
        if (nwit == f) {
            int id = store_set(sets, &nsets, f, wit);
            for (int r = 0; r < wn; r++) if (!in_host_value(lo + r) && avoids_q(wit, f, lo + r)) status[r] = id;
        }
        long long searches = 0, found_n = 0, nodes_dec = 0, max_one = 0;
        double deadline = now_s() + maxsec;
        long long caps[2] = { cap1, cap2 };
        int ncaps = cap2 > cap1 ? 2 : 1;
        for (int pass = 0; pass < ncaps; pass++) {
            cap_nodes = caps[pass];
            int hit_deadline = 0;
            for (int r = 0; r < wn; r++) if (status[r] == -4) status[r] = -3;
            for (int step = 0; step < wn; step++) {
                int r = desc ? wn - 1 - step : step;
                if (status[r] != -3) continue;
                if (now_s() > deadline) { hit_deadline = 1; break; }
                int q = lo + r;
                memset(blocked_, 0, sizeof(int) * (size_t) n);
                nodes = 0; aborted_ = 0;
                int ok = rec_avoid(0, f, 0, q);
                searches++;
                nodes_dec += nodes;
                if (nodes > max_one) max_one = nodes;
                if (ok) {
                    int w[MAXN];
                    for (int t = 0; t < f; t++) w[t] = val[ch[t]];
                    if (!free_values(w, f) || !avoids_q(w, f, q)) fail("internal error: the witness of an unblocked point is not valid");
                    found_n++;
                    int id = store_set(sets, &nsets, f, w);
                    for (int r2 = 0; r2 < wn; r2++) if (status[r2] == -3 && !in_host_value(lo + r2) && avoids_q(w, f, lo + r2)) status[r2] = id;
                } else if (!aborted_) {
                    status[r] = -2;
                } else {
                    status[r] = -4;
                }
            }
            if (pass == ncaps - 1) for (int r = 0; r < wn; r++) if (status[r] == -4) status[r] = -1;
            if (hit_deadline) break;
        }
        cap_nodes = -1;
        int nbl = 0, ncap = 0, nopen = 0;
        for (int r = 0; r < wn; r++) {
            if (in_host_value(lo + r)) continue;
            if (status[r] == -2) l2[nbl++] = lo + r;
            else if (status[r] == -1) l3[ncap++] = lo + r;
            else if (status[r] == -3) l4[nopen++] = lo + r;
        }
        print_record(hv, c, f, dp_nodes, dp_seconds, "window", lo, hi, nwin, searches, found_n, nodes_dec, max_one, nwin - nbl - ncap - nopen,
                     nsets, sets, "blocked", nbl, l2, "capped", ncap, l3, "open", nopen, l4, lo, 1, status, wn, now_s() - t0);
    }
    return 0;
}

static int sumblock_cmd(int given_f, long long cap1, long long cap2, double maxsec) {
    char line[65536];
    int hv[MAXN];
    static int sets[MAXN * MAXSETS];
    static int status[(VR + 1) / 2 + 8], l2[(VR + 1) / 2 + 8], l3[(VR + 1) / 2 + 8], l4[(VR + 1) / 2 + 8];
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        int c = parse_host(line, hv);
        if (c <= 0) fail("bad host line");
        double t0 = now_s();
        set_host(hv, c);
        nodes = 0;
        int f = alpha();
        long long dp_nodes = nodes;
        double dp_seconds = now_s() - t0;
        if (given_f > 0 && given_f != f) fail("the given f is not the value of the recursion");
        int clo = 2 * val[0] + 1, chi = 2 * val[n - 1] - 1;            /* the odd c: pair sums lie in [2 min, 2 max] */
        if (!(clo & 1)) clo++;
        if (!(chi & 1)) chi--;
        int wn = chi >= clo ? (chi - clo) / 2 + 1 : 0;
        if (wn > (VR + 1) / 2 + 8) fail("range too large");
        for (int r = 0; r < wn; r++) status[r] = -3;                 /* as in blocked_cmd */
        int nsets = 0;
        if (nwit == f) {
            int id = store_set(sets, &nsets, f, wit);
            for (int r = 0; r < wn; r++) if (avoids_c(wit, f, clo + 2 * r)) status[r] = id;
        }
        long long searches = 0, found_n = 0, nodes_dec = 0, max_one = 0;
        double deadline = now_s() + maxsec;
        long long caps[2] = { cap1, cap2 };
        int ncaps = cap2 > cap1 ? 2 : 1;
        for (int pass = 0; pass < ncaps; pass++) {
            cap_nodes = caps[pass];
            int hit_deadline = 0;
            for (int r = 0; r < wn; r++) if (status[r] == -4) status[r] = -3;
            for (int r = 0; r < wn; r++) {
                if (status[r] != -3) continue;
                if (now_s() > deadline) { hit_deadline = 1; break; }
                int cc = clo + 2 * r;
                memset(blocked_, 0, sizeof(int) * (size_t) n);
                nodes = 0; aborted_ = 0;
                int ok = rec_sum(0, f, 0, cc);
                searches++;
                nodes_dec += nodes;
                if (nodes > max_one) max_one = nodes;
                if (ok) {
                    int w[MAXN];
                    for (int t = 0; t < f; t++) w[t] = val[ch[t]];
                    if (!free_values(w, f) || !avoids_c(w, f, cc)) fail("internal error: the witness of a non-sum-blocking c is not valid");
                    found_n++;
                    int id = store_set(sets, &nsets, f, w);
                    for (int r2 = 0; r2 < wn; r2++) if (status[r2] == -3 && avoids_c(w, f, clo + 2 * r2)) status[r2] = id;
                } else if (!aborted_) {
                    status[r] = -2;
                } else {
                    status[r] = -4;
                }
            }
            if (pass == ncaps - 1) for (int r = 0; r < wn; r++) if (status[r] == -4) status[r] = -1;
            if (hit_deadline) break;
        }
        cap_nodes = -1;
        int nsb = 0, ncap = 0, nopen = 0;
        for (int r = 0; r < wn; r++) {
            if (status[r] == -2) l2[nsb++] = clo + 2 * r;
            else if (status[r] == -1) l3[ncap++] = clo + 2 * r;
            else if (status[r] == -3) l4[nopen++] = clo + 2 * r;
        }
        print_record(hv, c, f, dp_nodes, dp_seconds, "range", clo, chi, wn, searches, found_n, nodes_dec, max_one, wn - nsb - ncap - nopen,
                     nsets, sets, "sumblocking", nsb, l2, "capped", ncap, l3, "open", nopen, l4, clo, 2, status, wn, now_s() - t0);
    }
    return 0;
}

/* the reduced form of the dilated intervals (round 9): for a list of forbidden pair sums S and a list of forbidden elements
 * F, is there a free set of k elements of the host with no pair of sum in S and no element of F?  (For V = [0, m), odd centres
 * C and a 3-AP-free S a subset of C: f(2V u C) = max over S of |S| + h(S), where h(S) is the largest size of such a set for
 * S and F = F(S) = {(c + c')/4 : c != c' in S, 4 divides c + c'}; so the decision at k = 22 - |S| tells whether S lets a host
 * reach f = 22.)  Input, one decision per line: "k:c1,c2,...;y1,y2,..." (k = 0: f + 1 - |S|; the ";..." part may be absent). */
static int multisum_cmd(long long cap1, long long cap2, double maxsec) {
    char line[65536];
    int S[16];
    double deadline = now_s() + maxsec;
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        int k = 0, yv[16], ny = 0;
        char *p = line, *semi = strchr(line, ';');
        if (isdigit((unsigned char) line[0]) && (p = strchr(line, ':'))) { k = atoi(line); p++; }
        if (semi) *semi = 0;
        int ns = 0;
        for (char *tok = strtok(p, ", \t\r\n"); tok; tok = strtok(NULL, ", \t\r\n")) { char *end; long v = strtol(tok, &end, 10); if (end == tok || *end || ns >= 16) fail("bad sums line"); S[ns++] = (int) v; }
        if (ns < 1) fail("bad sums line");
        if (semi) for (char *tok = strtok(semi + 1, ", \t\r\n"); tok; tok = strtok(NULL, ", \t\r\n")) { char *end; long v = strtol(tok, &end, 10); if (end == tok || *end || ny >= 16) fail("bad forbidden list"); yv[ny++] = (int) v; }
        if (k == 0) k = best_[0] + 1 - ns;
        if (k < 1 || k > best_[0]) fail("k out of range");
        nsums_ = ns;
        for (int u = 0; u < ns; u++) sums_[u] = S[u];
        for (int j = 0; j < n; j++) forb_[j] = 0;
        for (int u = 0; u < ny; u++) { if (yv[u] < VLO || yv[u] > VHI) fail("forbidden element out of range"); int j = idx[yv[u] + VOFF]; if (j >= 0) forb_[j] = 1; }
        long long caps[2] = { cap1, cap2 };
        int ncaps = cap2 > cap1 ? 2 : 1, ok = 0, capped = 0, attempted = 0;
        long long nodes_dec = 0, nodes_one = 0;
        for (int pass = 0; pass < ncaps; pass++) {
            if (now_s() > deadline) break;
            cap_nodes = caps[pass];
            memset(blocked_, 0, sizeof(int) * (size_t) n);
            nodes = 0; aborted_ = 0;
            attempted = 1;
            ok = rec_multi(0, k, 0);
            nodes_one = nodes;
            nodes_dec += nodes;
            if (ok || !aborted_) break;
        }
        cap_nodes = -1;
        if (attempted && !ok && aborted_) capped = 1;
        printf("{\"sums\":[");
        for (int u = 0; u < ns; u++) printf("%s%d", u ? "," : "", S[u]);
        printf("],\"forbidden\":[");
        for (int u = 0; u < ny; u++) printf("%s%d", u ? "," : "", yv[u]);
        printf("],\"k\":%d,\"exists\":%d,\"capped\":%d,\"decided\":%d,\"nodes\":%lld,\"nodes_last\":%lld", k, ok, capped, attempted && !capped, nodes_dec, nodes_one);
        if (ok) {
            int w[MAXN];
            for (int t = 0; t < k; t++) w[t] = val[ch[t]];
            if (!free_values(w, k) || !avoids_c(w, k, S[0])) fail("internal error: the witness of a multi-sum decision is not valid");
            for (int u = 1; u < ns; u++) if (!avoids_c(w, k, S[u])) fail("internal error: the witness of a multi-sum decision has a forbidden pair");
            for (int u = 0; u < ny; u++) for (int t = 0; t < k; t++) if (w[t] == yv[u]) fail("internal error: the witness of a multi-sum decision contains a forbidden element");
            printf(",\"witness\":[");
            for (int t = 0; t < k; t++) printf("%s%d", t ? "," : "", w[t]);
            printf("]");
        }
        printf("}\n");
        fflush(stdout);
    }
    return 0;
}

/* -------------------------------------------------------------------------------------------------------------- */
/* brute force and the planted controls                                                                            */
/* -------------------------------------------------------------------------------------------------------------- */
static int brute(const int *vals, int cnt) {
    int w[MAXN], bestv = 0;
    for (uint32_t m = 0; m < (1u << cnt); m++) {
        int c = 0;
        for (int i = 0; i < cnt; i++) if (m >> i & 1) w[c++] = vals[i];
        if (c > bestv && free_values(w, c)) bestv = c;
    }
    return bestv;
}

static int witness_valid(const int *vals, int cnt, const int *w, int k) {
    /* w is a subset of the host, has k elements and is free */
    for (int t = 0; t < k; t++) {
        int found = 0;
        for (int i = 0; i < cnt; i++) if (vals[i] == w[t]) { found = 1; break; }
        if (!found) return 0;
    }
    return free_values(w, k);
}

/* brute force: a free k-subset of vals completing no pair with q (mode 1), or with no pair of sum c (mode 2)? */
static int brute_avoid(const int *vals, int cnt, int k, int qc, int mode) {
    int w[MAXN];
    for (uint32_t m = 0; m < (1u << cnt); m++) {
        int c = 0;
        for (int i = 0; i < cnt; i++) if (m >> i & 1) w[c++] = vals[i];
        if (c != k || !free_values(w, k)) continue;
        if ((mode == 1 && avoids_q(w, k, qc)) || (mode == 2 && avoids_c(w, k, qc))) return 1;
    }
    return 0;
}

static int selftest9(int seeds) {
    uint64_t st = 0x243F6A8885A308D3ULL ^ 0x9E3779B97F4A7C15ULL;
    long tested = 0, rejected = 0, blocked_true = 0, sumblock_true = 0;
    int bad = 0;
    double t0 = now_s();
    cap_nodes = -1;
    for (int s = 0; s < seeds; s++) {
        int cnt = 2 + (int) (lcg(&st) % 10), hv[MAXN], used[64];
        memset(used, 0, sizeof used);
        for (int c = 0; c < cnt; c++) { int v; do v = (int) (lcg(&st) % 22) - 11; while (used[v + 11]); used[v + 11] = 1; hv[c] = v; }
        for (int i = 1; i < cnt; i++) { int x = hv[i], j = i - 1; while (j >= 0 && hv[j] > x) { hv[j + 1] = hv[j]; j--; } hv[j + 1] = x; }
        set_host(hv, cnt);
        int f = alpha();
        if (f != brute(hv, cnt)) { bad++; fprintf(stderr, "VIOLATION: brute force and the recursion disagree on f\n"); }
        int lo = 2 * hv[0] - hv[cnt - 1], hi = 2 * hv[cnt - 1] - hv[0];
        for (int q = lo; q <= hi; q++) {
            int in = 0;
            for (int i = 0; i < cnt; i++) if (hv[i] == q) in = 1;
            if (in) continue;
            /* by the definition: f(A u {q}) against f(A), by brute force */
            int hq[MAXN], m = 0, placed = 0;
            for (int i = 0; i < cnt; i++) { while (!placed && hv[i] > q) { hq[m++] = q; placed = 1; } hq[m++] = hv[i]; }
            if (!placed) hq[m++] = q;
            int fdef = brute(hq, m);
            int b = brute_avoid(hv, cnt, f, q, 1);                   /* a maximum free set avoiding q, by brute force */
            memset(blocked_, 0, sizeof(int) * (size_t) n);
            nodes = 0; aborted_ = 0;
            int ok = rec_avoid(0, f, 0, q);
            tested++;
            if (fdef != f + b) { bad++; fprintf(stderr, "VIOLATION: the definition and the brute-force search disagree on q = %d\n", q); }
            if (ok != b) { bad++; fprintf(stderr, "VIOLATION: rec_avoid %s a maximum free set avoiding %d where the brute force %s one\n", ok ? "finds" : "finds no", q, b ? "finds" : "finds no"); }
            if (ok) {
                int w[MAXN];
                for (int t = 0; t < f; t++) w[t] = val[ch[t]];
                if (!witness_valid(hv, cnt, w, f) || !avoids_q(w, f, q)) { bad++; fprintf(stderr, "VIOLATION: the witness of an unblocked point is not valid\n"); }
                /* control 1: the planted claim "q is blocked" is refuted by this witness */
                rejected++;
                /* control 2: the witness with its smallest element replaced by q is no witness (q is not in the host) */
                w[0] = q;
                if (witness_valid(hv, cnt, w, f)) { bad++; fprintf(stderr, "VIOLATION: a planted witness containing the point itself passed\n"); } else rejected++;
            } else {
                blocked_true++;
                /* control 3: a maximum free set of the host is planted as a witness for the blocked point: it must complete a pair with q */
                if (avoids_q(wit, f, q)) { bad++; fprintf(stderr, "VIOLATION: a maximum free set avoids a point the search calls blocked\n"); } else rejected++;
            }
        }
        for (int cc = 2 * hv[0] + 1; cc <= 2 * hv[cnt - 1] - 1; cc += 2) {
            int b = brute_avoid(hv, cnt, f, cc, 2);
            memset(blocked_, 0, sizeof(int) * (size_t) n);
            nodes = 0; aborted_ = 0;
            int ok = rec_sum(0, f, 0, cc);
            tested++;
            if (ok != b) { bad++; fprintf(stderr, "VIOLATION: rec_sum %s a maximum free set avoiding the sum %d where the brute force %s one\n", ok ? "finds" : "finds no", cc, b ? "finds" : "finds no"); }
            if (ok) {
                int w[MAXN];
                for (int t = 0; t < f; t++) w[t] = val[ch[t]];
                if (!witness_valid(hv, cnt, w, f) || !avoids_c(w, f, cc)) { bad++; fprintf(stderr, "VIOLATION: the witness of a non-sum-blocking c is not valid\n"); }
                /* control 1: the planted claim "c is sum-blocking" is refuted by this witness */
                rejected++;
            } else {
                sumblock_true++;
                /* control 3: a maximum free set of the host is planted as a witness: it must have a pair of sum c */
                if (avoids_c(wit, f, cc)) { bad++; fprintf(stderr, "VIOLATION: a maximum free set avoids a sum the search calls sum-blocking\n"); } else rejected++;
            }
        }
    }
    printf("{\"selftest\": \"r9dp round 9\", \"decisions\": %ld, \"blocked_true\": %ld, \"sumblocking_true\": %ld, \"planted_rejected\": %ld, \"violations\": %d, \"seconds\": %.3f}\n", tested, blocked_true, sumblock_true, rejected, bad, now_s() - t0);
    if (bad) { printf("VIOLATION: selftest failed\n"); return 10; }
    printf("CONTROL_OK\n");
    return 0;
}

static int selftest8(int seeds) {
    uint64_t st = 0x243F6A8885A308D3ULL;
    int bad = 0, tested = 0, rejected = 0;
    double t0 = now_s();
    cap_nodes = -1;
    for (int s = 0; s < seeds; s++) {
        int cnt = 1 + (int) (lcg(&st) % 14), hv[MAXN], used[64];
        memset(used, 0, sizeof used);
        for (int c = 0; c < cnt; c++) { int v; do v = (int) (lcg(&st) % 40) - 20; while (used[v + 20]); used[v + 20] = 1; hv[c] = v; }
        for (int i = 1; i < cnt; i++) { int x = hv[i], j = i - 1; while (j >= 0 && hv[j] > x) { hv[j + 1] = hv[j]; j--; } hv[j + 1] = x; }
        int b = brute(hv, cnt);
        set_host(hv, cnt);
        int f = alpha();
        int W[MAXN];
        memcpy(W, wit, sizeof(int) * (size_t) (f > 0 ? f : 1));
        tested++;
        if (f != b) { bad++; fprintf(stderr, "VIOLATION: brute %d vs r9dp %d on a host of %d points\n", b, f, cnt); }
        if (f > 0 && !witness_valid(hv, cnt, W, f)) { bad++; fprintf(stderr, "VIOLATION: the witness of the recursion is not valid\n"); }
        if (f + 1 <= n) {
            memset(blocked_, 0, sizeof(int) * (size_t) n);
            if (rec(0, f + 1, 0)) { bad++; fprintf(stderr, "VIOLATION: a free set of size f + 1 was found\n"); } else rejected++;
        }
        if (f > 0) for (int i = 0; i < cnt; i++) {
            int inwit = 0;
            for (int t = 0; t < f; t++) if (W[t] == hv[i]) inwit = 1;
            if (inwit) continue;
            int w2[MAXN];
            memcpy(w2, W, sizeof(int) * (size_t) f);
            w2[f] = hv[i];
            for (int a = 1; a <= f; a++) { int x = w2[a], j = a - 1; while (j >= 0 && w2[j] > x) { w2[j + 1] = w2[j]; j--; } w2[j + 1] = x; }
            if (witness_valid(hv, cnt, w2, f + 1)) { bad++; fprintf(stderr, "VIOLATION: a planted (f + 1)-witness was accepted\n"); } else rejected++;
        }
    }
    printf("{\"selftest\": \"r9dp recursion (as round 8)\", \"hosts\": %d, \"planted_rejected\": %d, \"violations\": %d, \"seconds\": %.3f}\n", tested, rejected, bad, now_s() - t0);
    if (bad) { printf("VIOLATION: selftest failed\n"); return 10; }
    printf("CONTROL_OK\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && !strcmp(argv[1], "selftest")) return selftest8(argc >= 3 ? atoi(argv[2]) : 300);
    if (argc >= 2 && !strcmp(argv[1], "multisum")) {
        long long cap1 = 20000000, cap2 = 3000000000LL;
        double maxsec = 600;
        const char *hostfile = NULL;
        for (int i = 2; i < argc; i++) {
            if (!strncmp(argv[i], "cap1=", 5)) cap1 = atoll(argv[i] + 5);
            else if (!strncmp(argv[i], "cap2=", 5)) cap2 = atoll(argv[i] + 5);
            else if (!strncmp(argv[i], "maxsec=", 7)) maxsec = atof(argv[i] + 7);
            else if (!strncmp(argv[i], "host=", 5)) hostfile = argv[i] + 5;
            else fail("unknown option");
        }
        if (!hostfile) fail("multisum needs host=FILE (the base V of the reduced form: its f is computed by the recursion)");
        FILE *fh = fopen(hostfile, "r");
        if (!fh) { perror("r9dp: host"); return 2; }
        char hline[65536];
        if (!fgets(hline, sizeof hline, fh)) fail("empty host file");
        fclose(fh);
        int hv[MAXN], c = parse_host(hline, hv);
        if (c <= 0) fail("bad host line");
        set_host(hv, c);
        nodes = 0;
        int f = alpha();
        printf("{\"host_file\":true,\"N\":%d,\"f\":%d,\"dp_nodes\":%lld}\n", c, f, nodes);
        fflush(stdout);
        return multisum_cmd(cap1, cap2, maxsec);
    }
    if (argc >= 2 && !strcmp(argv[1], "selftest9")) return selftest9(argc >= 3 ? atoi(argv[2]) : 300);
    if (argc >= 2 && (!strcmp(argv[1], "blocked") || !strcmp(argv[1], "sumblock"))) {
        int sum = !strcmp(argv[1], "sumblock"), given_f = 0, desc = 0;
        long long cap1 = 2000000, cap2 = 400000000LL;
        double maxsec = 600;
        for (int i = 2; i < argc; i++) {
            if (!strncmp(argv[i], "f=", 2)) given_f = atoi(argv[i] + 2);
            else if (!strncmp(argv[i], "cap1=", 5)) cap1 = atoll(argv[i] + 5);
            else if (!strncmp(argv[i], "cap2=", 5)) cap2 = atoll(argv[i] + 5);
            else if (!strncmp(argv[i], "maxsec=", 7)) maxsec = atof(argv[i] + 7);
            else if (!strcmp(argv[i], "order=desc")) desc = 1;
            else fail("unknown option");
        }
        return sum ? sumblock_cmd(given_f, cap1, cap2, maxsec) : blocked_cmd(given_f, cap1, cap2, maxsec, desc);
    }
    for (int i = 1; i < argc; i++) if (argv[i][0] != '-' || strcmp(argv[i], "--")) fail("unknown command (selftest, selftest9, blocked, sumblock, multisum)");
    char line[65536];
    int hv[MAXN];
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        int c = parse_host(line, hv);
        if (c <= 0) fail("bad host line");
        double t0 = now_s();
        set_host(hv, c);
        nodes = 0;
        int f = alpha();
        if (nwit != f || !free_values(wit, nwit)) fail("internal error: witness of the recursion is not free of size f");
        printf("{\"host\":[");
        for (int i = 0; i < c; i++) printf("%s%d", i ? "," : "", hv[i]);
        printf("],\"N\":%d,\"f\":%d,\"witness\":[", c, f);
        for (int i = 0; i < nwit; i++) printf("%s%d", i ? "," : "", wit[i]);
        printf("],\"nodes\":%lld,\"seconds\":%.3f}\n", nodes, now_s() - t0);
        fflush(stdout);
    }
    return 0;
}
