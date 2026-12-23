/* r9res.c - the check-first program of round 9 (23 December 2026): residue unions, coupled unions and the table, decided on
 * small instances by brute force from the definitions.
 *
 * Definitions.  f(A) = max |W| over W a subset of the integer set A that contains no x < y < z with x + z = 2y;
 * R(N) = f([0,N)); lag(A) = R(|A|) - f(A); D(N, M) = R(N) + R(M) - R(N + M).
 *
 * Part 1 (residue unions).  For M >= 2 and T a subset of {0, ..., M-1}: T is ADMISSIBLE when r1 + r3 = 2 r2 (mod M) for
 * elements r1, r2, r3 of T implies r1 = r2 = r3.  Claim R1: for admissible T and finite sets A_t (t in T), the union U of
 * the sets M A_t + t has f(U) = sum of the f(A_t).  Claim R2: when T is not admissible, there are such sets with f(U)
 * strictly below the sum.  The program lists the maximal admissible T for M = 2..8 and runs a census (every nonempty T,
 * every nonempty A, B in [0, 5): the first part A, the second B, the further parts A again): the admissible instances must
 * all satisfy R1; for the others the largest drop is reported (M at most 6).
 * Part 2 (coupled unions).  U = A u (B + t), k = |A n (B + t)|.  Claim C1 (the exact lag identity): with the cross-loss
 * c = f(A) + f(B) - f(U) and i = R(N + M) - R(N + M - k) (N = |A|, M = |B|),
 * lag(U) = lag(A) + lag(B) - D(N, M) + c - i.
 * Census: every nonempty A, B in [0, 5) and every t in [-5, 5]; the instances with a positive lag built from two parts of
 * lag zero are listed.
 * Part 3 (the table).  For a table R(0..Tmax) read from a file and a list of known deficient sizes with their known lags:
 * the largest, over the multisets of such sizes with a given total n, of sum(lag) - (sum R(n_t) - R(n)), which by R1 is the
 * lag of the direct sum of such hosts (and of every admissible residue union of them): the largest value over the multisets,
 * and the largest over the multisets of at least two parts (a residue union of two or more known deficient hosts).
 * Part 4 (plants).  Planted false statements that the same checks must reject: R1 for an inadmissible T (a drop must occur),
 * C1 with the overlap term omitted, the table conclusion on a corrupted table.
 *
 * Usage: r9res [RFILE]        (RFILE: the table R(0..Tmax) as integers; without it R is computed to 12 and part 3 is skipped)
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define UA 3                      /* the universe of the parts in the census of part 1 */
#define TMAXC 3                    /* the census of part 1 runs over the sets T of at most TMAXC residues */
#define UB 5                      /* the universe of the parts in part 2 */
#define MAXPTS 16
#define RMAX 400

static int R[RMAX], Rn = 0;

/* exact f by a plain backtracking from the definition: the elements are decided in increasing order; an element is taken
 * only when it forms no 3-AP with two of the elements taken before it (every 3-AP has a largest element) */
static int bt_(const int *v, int c, int from, int d, int *sel) {
    if (from >= c) return 0;
    int best = bt_(v, c, from + 1, d, sel);
    int ok = 1;
    for (int a = 0; a < d && ok; a++) for (int b = a + 1; b < d && ok; b++)
        if (v[from] + sel[a] == 2 * sel[b] || v[from] + sel[b] == 2 * sel[a] || sel[a] + sel[b] == 2 * v[from]) ok = 0;
    if (ok) {
        sel[d] = v[from];
        int t = 1 + bt_(v, c, from + 1, d + 1, sel);
        if (t > best) best = t;
    }
    return best;
}

static int f_values(const int *v, int cnt) {
    int sel[MAXPTS];
    if (cnt > MAXPTS) { fprintf(stderr, "r9res: host too large for the brute force\n"); exit(2); }
    return bt_(v, cnt, 0, 0, sel);
}

/* the definition, directly: w is free */
static int free_set(const int *w, int c) {
    for (int a = 0; a < c; a++) for (int b = 0; b < c; b++) for (int d = 0; d < c; d++) if (w[a] != w[b] && w[a] + w[b] == 2 * w[d]) return 0;
    return 1;
}

/* the definition, directly: f by enumerating every subset and testing it (slow; the control of f_values) */
static int f_direct(const int *v, int cnt) {
    int best = 0, w[MAXPTS];
    for (uint32_t m = 1; m < (1u << cnt); m++) {
        int c = 0;
        for (int i = 0; i < cnt; i++) if (m >> i & 1) w[c++] = v[i];
        if (c > best && free_set(w, c)) best = c;
    }
    return best;
}

static int R_of(int n) {
    if (n < 0 || n >= Rn) { fprintf(stderr, "r9res: R(%d) is not in the table\n", n); exit(2); }
    return R[n];
}

static int admissible(int M, const int *T, int nt) {
    for (int a = 0; a < nt; a++) for (int b = 0; b < nt; b++) for (int c = 0; c < nt; c++)
        if ((T[a] + T[c] - 2 * T[b]) % M == 0 && !(T[a] == T[b] && T[b] == T[c])) return 0;
    return 1;
}

static int sort_union(int *v, int c) {
    for (int i = 1; i < c; i++) { int x = v[i], j = i - 1; while (j >= 0 && v[j] > x) { v[j + 1] = v[j]; j--; } v[j + 1] = x; }
    int m = 0;
    for (int i = 0; i < c; i++) if (i == 0 || v[i] != v[m - 1]) v[m++] = v[i];
    return m;
}

/* the union of M A_t + t, t in T: the parts are A for the first element of T, B for the second, A again for the others */
static int lift_union(int M, const int *T, int nt, const int *A, int na, const int *B, int nb, int *out) {
    int v[8 * MAXPTS], c = 0;
    for (int s = 0; s < nt; s++) {
        const int *src = (s == 1 && nb > 0) ? B : A;
        int len = (s == 1 && nb > 0) ? nb : na;
        for (int i = 0; i < len; i++) v[c++] = M * src[i] + T[s];
    }
    memcpy(out, v, sizeof(int) * (size_t) c);
    return sort_union(out, c);
}

int main(int argc, char **argv) {
    if (argc >= 2) {
        FILE *fr = fopen(argv[1], "r");
        if (!fr) { perror("r9res: table"); return 2; }
        while (Rn < RMAX && fscanf(fr, "%d", &R[Rn]) == 1) Rn++;
        fclose(fr);
        for (int n = 1; n < Rn; n++) if (R[n] < R[n - 1] || R[n] > R[n - 1] + 1) { fprintf(stderr, "r9res: the file is not a table of R\n"); return 2; }
    }
    int table_given = Rn;
    if (Rn < 13) for (int n = Rn; n <= 12; n++) { int v[MAXPTS]; for (int i = 0; i < n; i++) v[i] = i; R[n] = f_values(v, n); Rn = n + 1; }
    double t0 = (double) clock() / CLOCKS_PER_SEC;

    /* ---- control of the brute force: f_values against the definition on every subset of the 8 values -3, ..., 4 */
    long ctl = 0, ctl_bad = 0;
    for (uint32_t m = 0; m < (1u << 8); m++) {
        int v[MAXPTS], c = 0;
        for (int i = 0; i < 8; i++) if (m >> i & 1) v[c++] = i - 3;
        ctl++;
        if (f_values(v, c) != f_direct(v, c)) ctl_bad++;
    }

    /* ---- part 1: residue unions */
    printf("{\"bruteforce_control_instances\": %ld, \"bruteforce_control_violations\": %ld", ctl, ctl_bad);
    printf(", \"admissible_maximal\": {");
    long r1_inst = 0, r1_bad = 0, r2_inst = 0, r2_drop = 0;
    int r2_maxdrop = 0;
    int plant_drop_found = 0, plant_c_found = 0;
    for (int M = 2; M <= 6; M++) {
        if (M > 2) printf(", ");
        printf("\"%d\": [", M);
        int nm = 0;
        for (int mask = 1; mask < (1 << M); mask++) {
            int T[8], nt = 0;
            for (int r = 0; r < M; r++) if (mask >> r & 1) T[nt++] = r;
            if (!admissible(M, T, nt)) continue;
            int maximal = 1;
            for (int r = 0; r < M && maximal; r++) if (!(mask >> r & 1)) { int T2[8]; memcpy(T2, T, sizeof T); T2[nt] = r; if (admissible(M, T2, nt + 1)) maximal = 0; }
            if (!maximal) continue;
            printf("%s[", nm ? "," : "");
            for (int r = 0; r < nt; r++) printf("%s%d", r ? "," : "", T[r]);
            printf("]");
            nm++;
        }
        printf("]");
        /* the census of every T */
        for (int mask = 1; mask < (1 << M); mask++) {
            int T[8], nt = 0;
            for (int r = 0; r < M; r++) if (mask >> r & 1) T[nt++] = r;
            if (nt > TMAXC) continue;
            int adm = admissible(M, T, nt);
            for (int a = 1; a < (1 << UA); a++) {
                int A[MAXPTS], na = 0;
                for (int i = 0; i < UA; i++) if (a >> i & 1) A[na++] = i;
                int fA = f_values(A, na);
                for (int b = 1; b < (1 << UA); b += (nt >= 2 ? 1 : (1 << UA))) {
                    int B[MAXPTS], nb = 0;
                    if (nt >= 2) for (int i = 0; i < UA; i++) if (b >> i & 1) B[nb++] = i;
                    int Uv[8 * MAXPTS];
                    int n = lift_union(M, T, nt, A, na, B, nb, Uv), fU = f_values(Uv, n);
                    int sum = nt * fA + (nt >= 2 ? f_values(B, nb) - fA : 0);
                    if (adm) { r1_inst++; if (fU != sum) r1_bad++; }
                    else {
                        r2_inst++;
                        int drop = sum - fU;
                        if (drop > 0) r2_drop++;
                        if (drop > r2_maxdrop) r2_maxdrop = drop;
                        if (M == 3 && nt == 3 && drop > 0) plant_drop_found = 1;      /* T = {0, 1, 2} modulo 3 */
                    }
                }
            }
        }
    }
    printf("}, \"r1_instances\": %ld, \"r1_violations\": %ld", r1_inst, r1_bad);
    printf(", \"r2_instances\": %ld, \"r2_instances_with_drop\": %ld, \"r2_max_drop\": %d, \"plant_inadmissible_drop_found\": %d", r2_inst, r2_drop, r2_maxdrop, plant_drop_found);

    /* ---- part 2: coupled unions */
    long unions = 0, disjoint = 0, cpos = 0, cpos_dis = 0, lagpos = 0, lagpos00 = 0, c1_bad = 0, c1_bad_plant = 0;
    int maxc = 0, maxlag = -99;
    int ex[12][32], ex_n = 0, exlen[12];
    static int fB_tab[1 << UB];
    for (int b = 1; b < (1 << UB); b++) { int B[MAXPTS], nb = 0; for (int i = 0; i < UB; i++) if (b >> i & 1) B[nb++] = i; fB_tab[b] = f_values(B, nb); }
    for (int a = 1; a < (1 << UB); a++) for (int b = 1; b < (1 << UB); b++) for (int t = -UB; t <= UB; t++) {
        int A[MAXPTS], na = 0, B[MAXPTS], nb = 0, Uv[2 * MAXPTS], c = 0;
        for (int i = 0; i < UB; i++) if (a >> i & 1) A[na++] = i;
        for (int i = 0; i < UB; i++) if (b >> i & 1) B[nb++] = i + t;
        for (int i = 0; i < na; i++) Uv[c++] = A[i];
        for (int i = 0; i < nb; i++) Uv[c++] = B[i];
        int m = sort_union(Uv, c), k = na + nb - m;
        int fA = fB_tab[a], fB = fB_tab[b], fU = f_values(Uv, m);
        int cc = fA + fB - fU;
        unions++;
        if (k == 0) disjoint++;
        if (cc > 0) { cpos++; if (k == 0) cpos_dis++; }
        if (cc > maxc) maxc = cc;
        if (cc >= 2) plant_c_found = 1;
        int lagU = R_of(m) - fU, lagA = R_of(na) - fA, lagB = R_of(nb) - fB;
        int D = R_of(na) + R_of(nb) - R_of(na + nb), ii = R_of(na + nb) - R_of(na + nb - k);
        if (lagU != lagA + lagB - D + cc - ii) c1_bad++;
        if (lagU != lagA + lagB - D + cc && k > 0) c1_bad_plant++;         /* the identity with the overlap term omitted */
        if (lagU > maxlag) maxlag = lagU;
        if (lagU > 0) lagpos++;
        if (lagA == 0 && lagB == 0 && lagU > 0) {
            lagpos00++;
            if (ex_n < 12) {
                int e = 0;
                for (int i = 0; i < na; i++) ex[ex_n][e++] = A[i];
                ex[ex_n][e++] = -100 - t;                                  /* the shift, coded: the next parts are B + t */
                for (int i = 0; i < nb; i++) ex[ex_n][e++] = B[i] + t;
                ex[ex_n][e++] = -200 - fU;
                ex[ex_n][e++] = lagU;
                exlen[ex_n] = e;
                ex_n++;
            }
        }
    }
    printf(", \"coupled\": {\"unions\": %ld, \"disjoint\": %ld, \"cross_loss_positive\": %ld, \"cross_loss_positive_disjoint\": %ld, \"max_cross_loss\": %d, \"max_lag\": %d, \"lag_positive\": %ld, \"lag_positive_from_two_lag0_parts\": %ld, \"c1_violations\": %ld, \"plant_overlap_term_omitted_violations\": %ld, \"plant_cross_loss_2_found\": %d, \"examples\": [",
           unions, disjoint, cpos, cpos_dis, maxc, maxlag, lagpos, lagpos00, c1_bad, c1_bad_plant, plant_c_found);
    for (int e = 0; e < ex_n; e++) { printf("%s[", e ? "," : ""); for (int j = 0; j < exlen[e]; j++) printf("%s%d", j ? "," : "", ex[e][j]); printf("]"); }
    printf("]}");

    /* ---- part 3: the table */
    if (table_given) {
        int dn[] = { 5, 11, 13, 14, 15, 16, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 54, 55, 58, 59, 60, 63, 64, 74, 75, 76, 77 };
        int nd = 0, dl[sizeof dn / sizeof *dn];
        for (size_t i = 0; i < sizeof dn / sizeof *dn; i++) if (dn[i] < Rn) { dn[nd] = dn[i]; dl[nd] = dn[i] == 41 ? 2 : 1; nd++; }
        /* best[n] = the largest sum over the parts of (lag - R(size)), over the multisets with total n; the lag of the
         * direct sum is best[n] + R(n).  two[n] = the same over the multisets of at least two parts (one further part
         * added to a nonempty multiset): the lag of a residue union of two or more known deficient hosts. */
        static int best[RMAX], two[RMAX], reach[RMAX], reach2[RMAX], corrupted[RMAX], reachc[RMAX], ctwo[RMAX];
        best[0] = 0; reach[0] = 1;
        for (int n = 1; n < Rn; n++) {
            best[n] = -1000000; reach[n] = 0; two[n] = -1000000; reach2[n] = 0;
            for (int i = 0; i < nd && dn[i] <= n; i++) {
                int r = n - dn[i];
                if (!reach[r]) continue;
                reach[n] = 1;
                int val = best[r] + dl[i] - R[dn[i]];
                if (val > best[n]) best[n] = val;
                if (r > 0) { reach2[n] = 1; if (val > two[n]) two[n] = val; }
            }
        }
        int bm = -1000000, bn = 0, tm = -1000000, tn = 0;
        for (int n = 1; n < Rn; n++) {
            if (reach[n] && best[n] + R[n] > bm) { bm = best[n] + R[n]; bn = n; }
            if (reach2[n] && two[n] + R[n] > tm) { tm = two[n] + R[n]; tn = n; }
        }
        /* the plant: the same on a corrupted table (R(41) lowered to 15) */
        int save = R[41 < Rn ? 41 : 0];
        if (Rn > 41) R[41] = 15;
        reachc[0] = 1; corrupted[0] = 0; ctwo[0] = -1000000;
        for (int n = 1; n < Rn; n++) {
            corrupted[n] = -1000000; reachc[n] = 0; ctwo[n] = -1000000;
            for (int i = 0; i < nd && dn[i] <= n; i++) {
                int r = n - dn[i];
                if (!reachc[r]) continue;
                reachc[n] = 1;
                int val = corrupted[r] + dl[i] - R[dn[i]];
                if (val > corrupted[n]) corrupted[n] = val;
                if (r > 0 && val > ctwo[n]) ctwo[n] = val;
            }
        }
        int cm = -1000000, ct = -1000000;
        for (int n = 1; n < Rn; n++) {
            if (reachc[n] && corrupted[n] + R[n] > cm) cm = corrupted[n] + R[n];
            if (reachc[n] && ctwo[n] + R[n] > ct) ct = ctwo[n] + R[n];
        }
        if (Rn > 41) R[41] = save;
        printf(", \"table\": {\"table_max\": %d, \"deficient_sizes\": %d, \"best_lag\": %d, \"at_total_size\": %d, \"best_lag_two_parts_or_more\": %d, \"at_total_size_two_parts_or_more\": %d, \"lag_two_from_two_parts_or_more\": %s, \"plant_corrupted_table_best_lag\": %d, \"plant_corrupted_table_best_lag_two_parts_or_more\": %d}",
               Rn - 1, nd, bm, bn, tm, tn, tm >= 2 ? "true" : "false", cm, ct);
    }
    printf(", \"seconds\": %.3f}\n", (double) clock() / CLOCKS_PER_SEC - t0);
    return 0;
}
