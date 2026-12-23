# Theorems and Proofs — Deficient Hosts, Exact $m = 73$ Classification, and Structural Obstructions for Erdős Problem #201(ii)

This document collects the verified mathematical proofs and machine-checked propositions underlying [`rolottr/erdos-201-deficient-hosts`](https://github.com/rolottr/erdos-201-deficient-hosts) (`v0.1.0`), synthesized strictly from the blind-reviewed proof packets (`NO OBJECTION FOUND`, 2026-12-22 to 2026-12-23).

## 0. Conventions and Notation

All sets are finite subsets of $\mathbb{Z}$. A set $W \subset \mathbb{Z}$ is **free** (3-AP-free) if it contains no distinct $x, y, z$ with $x + z = 2y$. For a finite $A \subset \mathbb{Z}$:
- $f(A) := \max\{|W| : W \subseteq A,\; W \text{ free}\}$;
- $R(N) = R_3(N) := f([0, N))$;
- $G(N) = G_3(N) := \min\{f(A) : |A| = N\}$;
- $\mathrm{lag}(A) := R(|A|) - f(A)$ and $L(N) := R(N) - G(N)$;
- $A$ is **extremal** if $\mathrm{lag}(A) = 0$, and **deficient** if $\mathrm{lag}(A) \ge 1$; a size $N$ is **deficient** if $G(N) < R(N)$;
- a point $p \notin A$ is **blocked** for $A$ if $f(A \cup \{p\}) = f(A)$, and $\mathrm{Bl}(A)$ denotes the set of blocked points of $A$;
- an integer $s \ge 1$ is an **increment size** if $R(s) = R(s - 1) + 1$ (with $R(0) = 0$); $s_k$ denotes the $k$-th increment size, so $s_1 = 1, s_2 = 2, s_3 = 4$, $R(s_k) = k$, and $R(s_k - 1) = k - 1$;
- for $N \ge 1$, $\sigma(N) := \max\{s_k \le N\}$ is the start of the plateau of $R$ containing $N$, and $e(s) := \max\{m \ge s : R(m) = R(s)\}$ is its right endpoint;
- for $a \ge 0$, $M(a) := \max\{|A| : A \subset \mathbb{Z} \text{ finite},\; f(A) \le a\}$, $I(a) := \max\{N \ge 0 : R(N) \le a\} = s_{a+1} - 1$, and $X(a) := M(a) - I(a) \ge 0$ is the **excess**;
- $D(N, M) := R(N) + R(M) - R(N + M) \ge 0$ is the **subadditivity defect** of $R$.

Elementary facts used throughout:
- **Deletion lemma:** If $f(U) < |U|$, then there exists $x \in U$ with $f(U \setminus \{x\}) = f(U)$ (pick any $x$ outside a maximum free subset $W$ of $U$).
- **Blocked-point characterization:** $p \notin A$ is blocked for $A$ iff every maximum free subset of $A$ contains two elements that form a 3-AP with $p$. In particular, $\mathrm{Bl}(A) \subseteq [2\min A - \max A,\; 2\max A - \min A] \setminus A$.

---

## 1. Plateau Shape, Blocked-Extension Chains, and Exact Excess Criteria

**Lemma 1 (Closure to the left inside a plateau).** If $N \ge 2$, $R(N) = R(N - 1)$, and $G(N) < R(N)$, then $G(N - 1) < R(N - 1)$.

*Proof.* Let $V$ be an $N$-point set with $f(V) \le R(N) - 1 < |V|$. By the deletion lemma, some $x \in V$ satisfies $f(V \setminus \{x\}) = f(V) \le R(N) - 1 = R(N - 1) - 1$. $\square$

**Theorem 2 (Blocked-extension generation & plateau shape).**
1. For $N \ge 2$, $N$ is a deficient size iff there exist an increment size $t \le \sigma(N)$, an extremal $(t-1)$-point set $U$ with a blocked point $y$, and a chain $U \cup \{y\} = A_0 \subset A_1 \subset \dots \subset A_{N-t}$ with $|A_{N-t}| = N$ and $A_{i+1} = A_i \cup \{y_i\}$, $y_i \in \mathrm{Bl}(A_i)$. Every $A_i$ has $f(A_i) = R(t-1)$ and lag equal to the number of increment sizes in $(t-1, t+i]$.
2. Consequently, on every plateau $[s, e(s)]$, the deficient sizes form an initial segment $s, s+1, \dots, s+\ell_s$ (possibly empty, $\ell_s = -1$). Lag $\ge 2$ occurs iff such a chain crosses at least two increment sizes.

*Proof.* (1 $\Leftarrow$) Along the chain $f$ remains constant at $R(t-1) = R(t) - 1 \le R(N) - 1$, and $R(t+i) - R(t-1)$ counts increment sizes in $(t-1, t+i]$.
(1 $\Rightarrow$) Let $|V| = N$ with $f(V) \le R(N) - 1$. Repeatedly delete elements $x \in V$ preserving $f$ (possible whenever $|V'| > f(V)$) until reaching a subset $U$ of size $t - 1$ where $t$ is the unique increment size satisfying $R(t-1) = f(V)$ and $R(t) = f(V) + 1$ (note $t - 1 \ge f(V)$ since $R(m) \le m$). Then $U$ is an extremal $(t-1)$-point set, $f(U) = f(V)$, and every element of $V \setminus U$ added in any order is blocked at each step because $f(U) \le f(S) \le f(V) = f(U)$ for every $U \subseteq S \subseteq V$.
(2) Immediate from Lemma 1 and (1). $\square$

**Lemma 3 (Exact excess criteria & upper bound on $M(a)$).** For $N \ge 1$, $a \ge 0$, $k \ge 1$, and $1 \le j \le k$:
1. $G(N) \le a \iff M(a) \ge N$.
2. For $1 \le j \le R(N)$: $L(N) \ge j \iff M(R(N) - j) \ge N$.
3. $L(s_k) \ge j \iff X(k - j) \ge s_k - s_{k - j + 1} + 1$.
4. $M(a) \le a(a + 1)/2$; hence $G(N) \ge \lceil(\sqrt{8N + 1} - 1)/2\rceil \to \infty$.

*Proof.* (1)–(3) follow directly from monotonicity of $f$ and $I(k-j) = s_{k-j+1} - 1$.
(4) For any finite $A$, build a greedy free set $S \subseteq A$ in increasing order: include $x \in A$ whenever it forms no 3-AP with two earlier elements of $S$. Then $|S| \le f(A)$, and every rejected $x \in A \setminus S$ satisfies $x = 2z - y$ for some $y < z$ in $S$. Thus $|A \setminus S| \le |S|(|S|-1)/2$, giving $|A| \le |S|(|S|+1)/2 \le f(A)(f(A)+1)/2$. $\square$

**Proposition 4 (Machine; lag-3 threshold and nearest open target).** Using OEIS A003002 (`data/r3_table_211.txt`) and the lower bounds $X_{\mathrm{low}}(a)$ from all 35 known deficient sizes, the excess gap $T(a) - X_{\mathrm{low}}(a)$ to lag $3$ (where $T(a) = s_{a+3} - s_{a+1} + 1$) over $a = 0, \dots, 21$ has minimum **$3$**, attained at $a = 5$ ($N = 14, f \le 5$, excluded by the exact value $G_3(14) = 7$ formalized in `yaser92/erdos-201`) and $a = 13$ (**$N = 41, f \le 13$**, three points beyond the known 38-point 13-host). Lemma 3(4) alone rules out lag 3 for all $N \le 13$. Thus **$N = 41$ with $f \le 13$ is the nearest open lag-3 target** (`verify.py`).

---

## 2. Dilated Sets, Reduced Form, and Exact Classification at $m = 73$

**Lemma 5 (Reduced form of $2V \cup C$).** Let $V \subset \mathbb{Z}$ be finite and $C \subset \mathbb{Z}$ a finite set of odd integers. For any set $S$ of odd integers define
$$h(S) := \max\Bigl\{|W| : W \subseteq V,\; W \text{ free},\; \forall x < z \in W\;(x + z \notin S),\; \forall c \neq c' \in S\;\bigl(4 \mid (c+c') \Rightarrow \tfrac{c+c'}{4} \notin W\bigr)\Bigr\}.$$
Then
$$f(2V \cup C) = \max\bigl\{|S| + h(S) : S \subseteq C,\; S \text{ free}\bigr\}.$$

*Proof.* Every subset of $2V \cup C$ has the form $2W \cup S$ with $W \subseteq V$ and $S \subseteq C$. Consider any 3-AP $(u, v, w)$ in $2W \cup S$ ($u + w = 2v$, $u \neq w$):
- all three even $\iff$ 3-AP in $W$;
- all three odd $\iff$ 3-AP in $S$;
- $u, w$ even and $v$ odd $\iff u = 2x, w = 2z, v = c \in S$ with $x + z = c$;
- $u, w$ odd and $v$ even $\iff u = c, w = c', v = 2y$ with $c + c' = 4y$, i.e., $y = (c+c')/4 \in W$.
All other parity combinations contradict $u + w \equiv 0 \pmod 2$. Hence $2W \cup S$ is free iff $S$ is free and $W$ satisfies the defining constraints of $h(S)$. Taking the maximum over all free $S \subseteq C$ yields the identity. $\square$

**Lemma 6 (Centres out of reach).** If $c$ is odd and $c \notin \{x + z : x, z \in V,\; x \neq z\}$, then $f(2V \cup \{c\}) = f(V) + 1$ and $f(2V \cup C \cup \{c\}) \ge f(V) + 1$ for every odd set $C$.

*Proof.* Take $S = \{c\}$ in Lemma 5: both pair-sum and $(c+c')/4$ constraints are vacuous, so $h(\{c\}) = f(V)$. $\square$

For a single odd centre $c$, $f(2V \cup \{c\}) = f(V)$ iff every maximum free subset of $V$ has a pair summing to $c$; we call such $c$ **sum-blocking** for $V$.

**Proposition 7 (Machine; independent lag-2 hosts at $N = 41$).** For $V = [0, 39)$ ($R_3(39) = 14$) and each pair $C \in \{\{29,37\}, \{35,41\}, \{39,47\}\}$, the 41-point set $2\cdot[0,39) \cup C$ satisfies $f = 14 < 16 = R_3(41)$, so $G_3(41) \le 14$ (lag 2). This refutes the lag-1 conjecture `LD1` ($G_3(N) \ge R_3(N) - 1$). Verified by both independent C solvers (`r8` and `r9dp`) and by Lemma 5 ($h(\emptyset) = 14, h(\{c\}) = 13, h(C) = 12$). None of these three hosts, `backlands420`'s 41-point host, or their doubles $2V$ has a blocked point, so $f(2V \cup C) \ge 15$ for every nonempty odd $C$ (lag $\le 1$ on $42..50$ and $\le 2$ on $51..53$).

**Theorem 8 (Exact 22-set classification of $2\cdot[0,73) \cup C$).** Let $C$ be any finite set of odd integers.
1. The odd integers sum-blocking for $[0, 73)$ ($R_3(73) = 21$) are **exact**
   $$S_{73} = \{53, 61, 69, 71, 73, 75, 83, 91\}.$$
2. $f(2\cdot[0,73) \cup C) = 21$ holds if and only if $C$ is one of the **22 sets**:
   - $\emptyset$;
   - $\{c\}$ for $c \in S_{73}$ (8 singletons);
   - $\{61,73\}, \{69,71\}, \{69,73\}, \{69,75\}, \{71,73\}, \{71,75\}, \{71,83\}, \{73,75\}$ (8 pairs);
   - $\{69,71,73\}, \{69,71,75\}, \{69,73,75\}, \{71,73,75\}$ (4 triples);
   - $Q := \{69,71,73,75\}$ (1 quadruple).
   For every other odd set $C$, $f(2\cdot[0,73) \cup C) \ge 22$.
3. $Q_{77} := 2\cdot[0,73) \cup Q$ has $77$ points, $f(Q_{77}) = 21 < 22 = R_3(77)$, and **0 blocked points** across its 356 window points $[-144, 288] \setminus Q_{77}$. Hence no host $2\cdot[0,73) \cup C$ ($C$ odd) has $\ge 78$ points with $f = 21$.

*Proof.* (1) Odd $c \notin [1, 143]$ are settled by Lemma 6. For all 64 odd $c \in [1, 143] \setminus S_{73}$, `data/m73_sumblock.json` exhibits a 3-AP-free 21-subset of $[0,73)$ avoiding pair-sum $c$ (verified by `verify.py`). For the 8 centres in $S_{73}$, exhaustive constrained search (`r9dp sumblock`, plus dual-solver confirmation by `r8` + `r9dp` on all 8 singletons) establishes $h(\{c\}) = 20$.
(2) Any $C$ containing an odd $c \notin S_{73}$ has $f \ge 22$ by (1). For $C \subseteq S_{73}$, Lemma 5 reduces $f(2\cdot[0,73)\cup C) = 21$ to checking $|S| + h(S) \le 21$ over all 154 free subsets $S \subseteq S_{73}$ of size $|S| \ge 2$. `r9dp multisum` decides all 154 subsets: 140 admit a witness $W \subset [0,73)$ giving a verified 3-AP-free 22-subset $2W \cup S$ (`verify.py`), and exactly 14 admit none (`{53,71,75}`, `{61,71,73}`, `{61,73}`, `{69,71}`, `{69,71,75}`, `{69,73}`, `{69,73,75}`, `{69,73,91}`, `{69,75}`, `{71,73}`, `{71,73,83}`, `{71,75}`, `{71,83}`, `{73,75}`). Enumerating all $2^8 = 256$ subsets $C \subseteq S_{73}$ whose every free subset of size $\ge 2$ lies in these 14 yields exact count **22** sets (`verify.py`), with unique maximum $Q = \{69,71,73,75\}$.
(3) $f(Q_{77}) = 21$ is independently confirmed by both searches of `r8` and by `r9dp`. `data/q77_unblocked.json` provides 55 explicit 3-AP-free 21-subsets of $Q_{77}$ such that every one of the 356 window points $q \in [-144, 288] \setminus Q_{77}$ forms no 3-AP with at least one of these 55 sets (`verify.py`). $\square$

**Proposition 9 (Machine; $m = 81$ impossibility).** For every odd $c \in \mathbb{Z}$, $f(2\cdot[0,81) \cup \{c\}) = 23 = R_3(82)$.

*Proof.* Odd $c \notin [1, 159]$ are settled by Lemma 6 ($R_3(81) = 22$). For every odd $c \in \{1, 3, \dots, 159\}$, `data/m81_refutations.txt` contains a 3-AP-free 22-subset $W \subset [0, 81)$ with no pair summing to $c$ (verified for all 80 odd centres by `verify.py`), so $2W \cup \{c\}$ is a 3-AP-free 23-subset. Since $f(2\cdot[0,81) \cup \{c\}) \le R_3(81) + 1 = 23$, equality holds. $\square$

---

## 3. Lifts, Direct Sums, Admissible Residue Unions, and Coupled Unions

**Lemma 10 (Admissible residue unions & Roth obstruction).** Let $M \ge 2$ and $T \subseteq \{0, \dots, M-1\}$ satisfy: for all $r_1, r_2, r_3 \in T$, $r_1 + r_3 \equiv 2r_2 \pmod M \implies r_1 = r_2 = r_3$.
1. For any finite sets $A_t \subset \mathbb{Z}$ ($t \in T$), $f\bigl(\bigcup_{t \in T}(M\cdot A_t + t)\bigr) = \sum_{t \in T} f(A_t)$.
2. In particular, for lifts $M\cdot A + T$, $f(M\cdot A + T) = |T|\cdot f(A)$. Since $R_3(n)/n \to 0$ by Roth's theorem (1953), for every fixed host $A$ with $f(A) \ge 1$ there exists $n_1$ such that no lift of $A$ of size $\ge n_1$ is deficient.

*Proof.* (1) If $(x, y, z)$ is a 3-AP in $\bigcup_{t\in T} (M\cdot A_t + t)$ with residues $r_x, r_y, r_z \in T$, then $x + z = 2y$ implies $r_x + r_z \equiv 2r_y \pmod M$, hence $r_x = r_y = r_z$; thus every 3-AP stays inside a single residue class $M\cdot A_t + t$, so maximum free sets decompose independently across $t \in T$.
(2) A lift of size $n = |T|\cdot |A|$ has $f = (f(A)/|A|)\cdot n$. Since $f(A)/|A| > 0$ and $R_3(n)/n \to 0$ (Roth 1953), $f > R_3(n)$ for all sufficiently large $n$. $\square$

**Proposition 11 (Finiteness of the Cantor-scale mechanism).** Let $C_k = \{\sum_{i < k} \varepsilon_i 3^i : \varepsilon_i \in \{0, 1\}\} \subset [0, N_k)$ where $N_k = (3^k + 1)/2$. Then $C_k$ is free ($|C_k| = 2^k$), and by Behrend's lower bound $R_3(N) \ge N \exp(-(c + o(1))\sqrt{\log N})$ with $1 - \log 2/\log 3 > 0$, $R_3(N_k) > 2^k$ for all sufficiently large $k$. Thus $C_k$ is extremal on $[0, N_k)$ for finitely many $k$ only. $\square$

**Lemma 12 (Far direct sums and subadditivity defect).** Let $A, B \subset \mathbb{Z}$ be nonempty finite sets of sizes $N, M$ and $t \in \mathbb{Z}$ satisfy $t + \min B > \max(2\max A - \min A,\; \max A + \max B - \min B)$. Then $f(A \cup (B+t)) = f(A) + f(B)$, and
$$\mathrm{lag}(A \cup (B+t)) = \mathrm{lag}(A) + \mathrm{lag}(B) - D(N, M),$$
where $D(N, M) = R(N) + R(M) - R(N+M) \ge 0$ equals the number of increment sizes of $R$ in $(0, N]$ minus the number in $(M, M+N]$.

*Proof.* Put $B' = B + t$. Any 3-AP meeting both $A$ and $B'$ violates either $\min B' > 2\max A - \min A$ (when two points lie in $A$) or $\min B' > \max A + (\max B' - \min B')$ (when two points lie in $B'$). Thus $f(A \cup B') = f(A) + f(B)$. Expanding $R(N+M) - (f(A) + f(B))$ gives the lag identity, and $R(n) - R(m)$ counts increment sizes in $(m, n]$. $\square$

**Proposition 13 (Machine; direct-sum & residue-union obstruction through $N = 211$).**
1. Over all $1 \le N \le M$ with $N + M \le 80$, $D(N, M) = 0$ for exactly $21 + 17 = 38$ pairs and $D(N, M) = 1$ for $184$ pairs. A far direct sum of the $N = 41$ lag-2 host with an extremal $M$-host is deficient iff the window $(M, M+41]$ contains at least $15$ increment sizes; on OEIS A003002 through $M = 170$, this holds **only at $M = 1$** (`verify.py`).
2. Across all multisets of $\ge 2$ hosts drawn from the 35 known deficient sizes (34 of lag 1 and $N = 41$ of lag 2) with total size $\le 211$, the maximum lag of any far direct sum or admissible residue union is **$0$** (attained at total size $16$; verified by both `src/r9res.c` and `verify.py`).

**Lemma 14 (Two-sided parity sets & coupled-union lag identity).**
1. For finite $A, B \subset \mathbb{Z}$, $f(2A \cup (2B+1))$ is the maximum of $|W_A| + |W_B|$ over free $W_A \subseteq A$, $W_B \subseteq B$ with no $x < z \in W_A, y \in W_B$ satisfying $x + z = 2y + 1$ and no $y < y' \in W_B, x \in W_A$ satisfying $y + y' + 1 = 2x$. In particular $f(2A \cup (2B+1)) \le f(A) + f(B)$, strictly for $A = B = \{0, 1\}$.
2. For arbitrary finite $A, B \subset \mathbb{Z}$ ($|A| = N, |B| = M$) and any shift $t \in \mathbb{Z}$, let $U = A \cup (B + t)$, $k = |A \cap (B + t)|$, cross-loss $c := f(A) + f(B) - f(U) \ge 0$, and $i := R(N + M) - R(N + M - k) \ge 0$. Then
   $$\mathrm{lag}(U) = \mathrm{lag}(A) + \mathrm{lag}(B) - D(N, M) + c - i.$$
   Hence a coupled union of two lag-1 hosts achieves lag $\ge 2$ iff $c \ge D(N, M) + i$.

*Proof.* (1) Same parity decomposition as Lemma 5: cross-parity 3-APs are either $(2x, 2y+1, 2z)$ or $(2y+1, 2x, 2y'+1)$.
(2) Any free subset of $U$ intersects $A$ and $B + t$ in free sets, so $f(U) \le f(A) + f(B)$ and $c \ge 0$. Then
$$\mathrm{lag}(U) = R(N + M - k) - f(U) = (R(N + M) - i) - (f(A) + f(B) - c) = \mathrm{lag}(A) + \mathrm{lag}(B) - D(N, M) + c - i. \quad\square$$

**Proposition 15 (Refutation of defect-implies-deficiency).** The implication "$R_3(2N) < 2R_3(N) \implies G_3(2N) < R_3(2N)$" is **false**.

*Proof.* At $N = 2$: $R_3(4) = 3 < 4 = 2R_3(2)$, yet every 4-element integer set $\{a < b < c < d\}$ contains a free 3-subset (if $a + c = 2b$, then $\{a, b, d\}$ and $\{a, c, d\}$ cannot both be 3-APs, else $a + d = 2b = 2c \Rightarrow b = c$), so $G_3(4) = 3 = R_3(4)$. A second counterexample is $N = 4$: $R_3(8) = 4 < 6 = 2R_3(4)$, while Lemma 3(4) gives $M(3) \le 6 < 8$, forcing $G_3(8) = 4 = R_3(8)$. $\square$
