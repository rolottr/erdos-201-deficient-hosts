# Continue Research: Erdős Problem #201(ii) — Deficient Hosts & Ratio Frontier

> **How to use this file:** Copy everything below the horizontal rule into a fresh mathematician or AI research session (with this repository cloned locally) to continue attacking Erdős Problem #201(ii) without repeating already-closed dead ends.

---

## Prompt

You are continuing research on **Erdős Problem #201(ii)** from the verified frontier in `rolottr/erdos-201-deficient-hosts` (`v0.1.0`, 2026-12-23).

### 1. Exact Open Problem

For a finite set $A \subset \mathbb{Z}$, let $f(A)$ be the maximum cardinality of a 3-AP-free subset of $A$ (no distinct $x, y, z \in W$ with $x + z = 2y$). Define
$$R_3(N) := f(\{0, 1, \dots, N-1\}), \qquad G_3(N) := \min_{|A| = N} f(A), \qquad L(N) := R_3(N) - G_3(N).$$
Upstream Lean declaration (`google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/201.lean` at `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`):
```lean
Erdos201.erdos_201.parts.ii :
  Tendsto (fun N : ℕ => (R 3 N : ℝ) / (G 3 N : ℝ)) atTop (𝓝 1)
```
Both **Erdős #201(ii)** ($\lim_{N\to\infty} R_3(N)/G_3(N) = 1$) and the weaker question **whether $G_3(N) < R_3(N)$ holds for infinitely many $N$** (equivalently, whether the excess $X(a) := M(a) - I(a) \ge 1$ infinitely often, where $M(a) = \max\{|A| : f(A) \le a\}$ and $I(a) = s_{a+1}-1$) remain **OPEN**.

### 2. Verified Frontier in This Repository

Run `python3 verify.py --self-test && python3 verify.py` first (`< 2 s`) to confirm your environment. Key files:
- `data/sets.json`: 15 verified deficient hosts, including:
  - **4 new deficient sizes beyond `backlands420/erdos-201-separations` ($N \le 75$):**
    - $N = 60, f = 18 < 19 = R_3(60)$ (`n60_a`, `n60_b`: $P_{59} \cup \{59\}$ and $P_{59} \cup \{67\}$),
    - $N = 64, f = 19 < 20 = R_3(64)$ (`n64_a`, `n64_b`: $P_{63} \cup \{-34\}$ and $P_{63} \cup \{49\}$),
    - $N = 76, f = 21 < 22 = R_3(76)$ (`n76_m73_1..4`: 3-centre dilated hosts $2\cdot[0,73) \cup C$, plus `n76_p75c2`: $P_{75} \cup \{2\} = 2\cdot([0,73)\cup\{74\}) \cup \{73,75\}$),
    - $N = 77, f = 21 < 22 = R_3(77)$ (`n77_q77`: $Q_{77} = 2\cdot[0,73) \cup \{69,71,73,75\}$).
  - **3 independent lag-2 hosts at $N = 41$** ($f = 14 < 16 = R_3(41)$): $2\cdot[0,39) \cup \{29,37\}$, $\cup\{35,41\}$, $\cup\{39,47\}$.
  - **35 total known deficient sizes (29 above 16):** $\{5, 11, 13, 14, 15, 16, 26, 27, 30\text{--}38, 40\text{--}46, 54, 55, 58, 59, 60, 63, 64, 74, 75, 76, 77\}$.
- `data/public_sets.json`: Baseline 14 hosts from `backlands420/erdos-201-separations`.
- `data/r3_table_211.txt`: Exact $R_3(0..211)$ (OEIS `A003002`).
- `data/m73_sumblock.json`, `data/m73_multisum_*.jsonl`, `data/q77_unblocked.json`, `data/p75_blocked.json`, `data/m81_refutations.txt`: Complete certificates.
- `src/r8.c` (dual-search exact solver), `src/r9dp.c` (suffix-DP exact solver + constrained `blocked`/`sumblock`/`multisum` searches), `src/r9res.c` (residue-union & coupled-union census).
- `docs/THEOREMS.md`: Full proofs of all structural and obstruction theorems.
- Orthogonal lower bound (separate repo, already Lean-proved): `rolottr/erdos-201-three-ap-ratio` proves $G_3(N)/R_3(N) \ge 1242209/5120000$ for all $N \in \mathbb{N}$.

### 3. Banned Graveyard — Dead Ends Already Ruled Out (DO NOT REPEAT)

1. **Lag-1 law (`LD1`: $G_3(N) \ge R_3(N) - 1$ for all $N$):** **FALSE** at $N = 41$ ($G_3(41) \le 14 = R_3(41) - 2$).
2. **Pure dilated interval $2\cdot[0,73) \cup C$ ($C$ odd) beyond $N = 77$:** **COMPLETELY CLASSIFIED** (Theorem 4). Exactly 8 odd sum-blocking centres $\{53,61,69,71,73,75,83,91\}$ and exactly 22 centre sets $C$ give $f = 21$; unique maximum is $Q_{77}$ ($N = 77$), which has **0 blocked points** (all 356 window points certified unblocked). Never search $2\cdot[0,73) \cup C$ for $N \ge 78$.
3. **One-centre dilated interval at $m = 81$ ($N = 82$):** **IMPOSSIBLE** (all 80 odd centres in $[1, 159]$ explicitly refuted by 3-AP-free 22-subsets of $[0, 81)$, so $f(2\cdot[0,81)\cup\{c\}) = 23 = R_3(82)$ for every odd $c$).
4. **Iterated dilated lifts $2V \cup C$ of $N = 41$ lag-2 hosts:** All 3 dilated lag-2 hosts, `backlands420`'s 41-host, and their doubles $2V$ have **empty blocked sets**; hence $f(2V \cup C) \ge 15$ for all nonempty odd $C$, capping lag at $\le 1$ on $42..50$ and $\le 2$ on $51..53$.
5. **Fixed-host admissible lifts $M\cdot A + T$ for infinite families:** $f(M\cdot A + T) = |T|\cdot f(A)$ preserves density $f(A)/|A| > 0$, while $R_3(n)/n \to 0$ (Roth 1953), so lifts of any fixed host are deficient at **finitely many** sizes only.
6. **Cantor-scale unique maximizer mechanism $C_k$:** Fails for all large $k$ by Behrend's bound ($R_3((3^k+1)/2) > 2^k$).
7. **Far direct sums & admissible residue unions of known deficient hosts up to $N = 211$:** By Lemma 8 & Proposition 9, **no** multiset of $\ge 2$ hosts from all 35 known deficient sizes gives a deficient direct sum or admissible residue union at any total size $\le 211$ (max lag $= 0$, at $N = 16$). Direct sums of the $N = 41$ lag-2 host with extremal $M$-hosts are deficient **only** at $M = 1$ for all $1 \le M \le 170$.
8. **Naive defect-implies-deficiency law ($R_3(2N) < 2R_3(N) \Rightarrow G_3(2N) < R_3(2N)$):** **FALSE** at $N = 2$ ($R_3(4)=3 < 4$, $G_3(4)=3$) and $N = 4$ ($R_3(8)=4 < 6$, $G_3(8)=4$).
9. **3-/4-centre extensions of $2\cdot[0,39) \cup C$ ($C \subseteq \{29,35,37,39,41,47\}$):** All 20 triples ($N=42$) have $f=15$ (lag 1) and all 15 quadruples ($N=43$) have $f \in \{15, 16\}$ (lag $\le 1$). Also $P_{59}$'s two 60-point sons and $P_{63}$'s eight 64-point sons all have 0 blocked points.

### 4. Sharpest Next Attacks

Pick one concrete lane and enforce check-first verification (two independent solvers or exact certificates) on every new claim:

1. **Break $N = 77$ via non-interval dilated bases & the unfinished public chain $P_{75} \cup \{2\}$:**
   - $P_{75} \cup \{2\} = 2\cdot([0,73) \cup \{74\}) \cup \{73, 75\}$ ($N = 76, f = 21$) lies **outside** Theorem 4 because its even base is $[0,73) \cup \{74\}$ rather than $[0,73)$. Compute its blocked points using `r9dp blocked` and resolve the single capped point `146` of $P_{75}$.
   - More generally, search perturbed dilated bases $2\cdot B \cup C$ (where $B$ deletes/adds 1–3 boundary elements from $[0, m)$ at $m \in \{73, 81, 82, 91, 94\}$) to push deficient sizes into $78\text{--}82$ or beyond $82$ (note: reaching $M(21) \ge 82$ would give a **second lag-2 size** at $N = 82$, since $R_3(82) = 23$).
2. **Hunt for lag $\ge 3$ (nearest open target: $N = 41, f \le 13$):**
   - By Proposition 2, the minimum excess gap to lag 3 across $a \in [0, 21]$ is **3**, attained at $a = 13$ ($N = 41, f \le 13$, three points beyond the known 38-point 13-host), followed by gap **5** at $(a, N) \in \{(10, 32), (11, 36), (12, 40)\}$.
   - Pure dilated intervals stop at $f = 14$ for $N = 41$; try **coupled multi-scale / two-sided parity hosts** $2A \cup (2B+1)$ (Lemma 10) or local-search / simulated annealing over small-diameter sets guided by exact `r9dp` evaluation.
3. **Coupled unions on the frontier (Lemma 11):**
   - Lemma 11 proves $\mathrm{lag}(A \cup (B+t)) = \mathrm{lag}(A) + \mathrm{lag}(B) - D(N, M) + c - i$. To get lag $\ge 2$ from two lag-1 hosts (or a new deficient host at $N \ge 78$), engineer overlap/interleaving so the cross-loss $c = f(A) + f(B) - f(U)$ beats $D(N, M) + i$. Check pairs $(N, M)$ where $D(N, M)$ is small (e.g., $D(41, 41) = 9$, or smaller pairs from Corollary 5 where $D \in \{0, 1, 2\}$) with two-sided parity coupling $2A \cup (2B+1)$.
4. **Infinite-family separation construction ($X(a) \ge 1$ infinitely often):**
   - Because fixed-host lifts fail by Roth's theorem and direct sums fail by subadditivity defect, any infinite family of deficient sizes must use **growing-scale** constructions (e.g., Behrend-sphere / multi-dimensional lattice hosts with forced central sum-blocking or growing cross-loss $c \gg D(N, M)$). Prove even $G_3(N) < R_3(N)$ for infinitely many $N$ (an open Erdős–Graham question!).
5. **Lean 4 kernel certification of $N = 60, 64, 76, 77$ (and $N = 41$ lag 2):**
   - Formalize exact upper bounds $f(A) \le k$ (hence `Erdos201.G 3 N <= k < Erdos201.R 3 N`) in Lean 4 against pinned `google-deepmind/formal-conjectures` definitions (`Erdos201.G`, `Erdos201.R`), e.g. via compact branch-and-bound / SAT-DRAT / LRAT certificates checked inside Lean, upgrading the computer-assisted bounds to kernel-verified Lean theorems.
