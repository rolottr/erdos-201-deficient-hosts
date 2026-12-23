# Deficient Integer Hosts ($N = 60, 64, 76, 77$), Exact $m = 73$ Classification, and Structural Obstructions for Erdős Problem #201(ii)

**Version 0.1.0 (preliminary partial result).** All finite witnesses, refutation certificates, exact table theorems, and structural proofs in this repository come from frozen verification packets that passed independent cross-family blind adversarial review (`NO OBJECTION FOUND`, 2026-12-22 to 2026-12-23) and deterministic certificate/solver verification. They have **not** yet been formalized in Lean 4 or subjected to traditional human peer review.

**What is proved and what remains open:** Erdős Problem #201(ii) — whether $\lim_{N\to\infty} R_3(N)/G_3(N) = 1$, and even whether $G_3(N) < R_3(N)$ holds for infinitely many $N$ — remains **OPEN**. This repository establishes verified finite separations and structural classification/obstruction results for $k = 3$: four new deficient sizes **$N = 60, 64, 76, 77$** beyond the $N \le 75$ frontier of [`backlands420/erdos-201-separations`](https://github.com/backlands420/erdos-201-separations) (raising the known count of deficient sizes above $16$ from $25$ to **$29$**, and total known deficient sizes to **$35$**), three independent dilated-interval lag-2 witnesses at $N = 41$, the **exact 22-set classification** of all hosts $2\cdot[0,73) \cup C$ with odd $C$ achieving $f = 21$, complete **$m = 81$ sum-blocking impossibility** ($f(2\cdot[0,81)\cup\{c\}) = 23 = R_3(82)$ for every odd $c$), and structural / coupled-union obstruction theorems ruling out fixed-host lifts, direct sums, and admissible residue unions up to $N = 211$.

> **Continuing this research:** See [`CONTINUE_PROMPT.md`](CONTINUE_PROMPT.md) for a self-contained, copy-paste-ready handoff prompt with the verified frontier, banned-graveyard dead ends, and sharpest next attacks.

---

## 1. The Problem

Let $f(A)$ denote the largest cardinality of a 3-term-arithmetic-progression-free (3-AP-free) subset of a finite set $A \subset \mathbb{Z}$. Let

$$R_3(N) := f(\{0, 1, \dots, N-1\}), \qquad G_3(N) := \min_{|A| = N} f(A).$$

Clearly $G_3(N) \le R_3(N)$ for all $N$. An $N$-element set $A \subset \mathbb{Z}$ has **lag** $R_3(N) - f(A)$, and a size $N$ is **deficient** if $G_3(N) < R_3(N)$ (lag $\ge 1$). Erdős Problem #201 ([erdosproblems.com/201](https://www.erdosproblems.com/201); formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/201.lean) as `Erdos201.erdos_201.parts.ii`) asks in part (ii):

$$\lim_{N \to \infty} \frac{R_3(N)}{G_3(N)} = 1 \text{ ?}$$

This repository is complementary to our orthogonal Lean 4 lower-bound repository [`rolottr/erdos-201-three-ap-ratio`](https://github.com/rolottr/erdos-201-three-ap-ratio) (Palomar `PALOMAR-2026-12-22-000042`), which proves $G_3(N)/R_3(N) \ge 1242209/5120000$ uniformly for all $N \in \mathbb{N}$. Here we study the upper-bound / separation side: explicit deficient hosts ($G_3(N) \le R_3(N) - \text{lag}$) and structural obstructions to amplifying finite deficient hosts.

---

## 2. Headline Results

### A. Four New Deficient Sizes ($N = 60, 64, 76, 77$) & Independent $N = 41$ Lag-2 Hosts

All exact host sets and verified 3-AP-free witnesses of size $f$ are in [`data/sets.json`](data/sets.json). Every headline size below was decided by two independent C exact solvers (`src/r8.c` dual search and `src/r9dp.c` suffix-DP recursion, sharing no code) and re-checked in GitHub Actions CI:

| Size $N$ | Host $A$ | $f(A)$ | $R_3(N)$ | Lag | Exact Solvers | Status vs. Prior Frontier |
|---:|---|---:|---:|---:|---|---|
| **60** | $P_{59} \cup \{59\}$ and $P_{59} \cup \{67\}$ | **18** | 19 | 1 | `r8` (A & B) + `r9dp` | **New deficient size** (blocked extensions of `backlands420`'s 59-set) |
| **64** | $P_{63} \cup \{-34\}$ and $P_{63} \cup \{49\}$ | **19** | 20 | 1 | `r8` (A & B) + `r9dp` | **New deficient size** (blocked extensions of `backlands420`'s 63-set) |
| **76** | $2\cdot[0,73) \cup C$ ($C \subset \{69,71,73,75\}$, $|C|=3$) and $P_{75} \cup \{2\}$ | **21** | 22 | 1 | `r8` + `r9dp` | **New deficient size** (beats $N \le 75$) |
| **77** | $Q_{77} := 2\cdot[0,73) \cup \{69,71,73,75\}$ | **21** | 22 | 1 | `r8` (A & B) + `r9dp` | **New largest known deficient size** (beats $N \le 75$) |
| 41 | $2\cdot[0,39) \cup \{29,37\}$, $\cup\{35,41\}$, $\cup\{39,47\}$ | **14** | 16 | **2** | `r8` (A & B) + `r9dp` + reduced form | Independent dilated-interval lag-2 witnesses (`backlands420` first publicly exhibited $G_3(41) \le 14$) |
| 74 | $2\cdot[0,73) \cup \{53\}$ and $2\cdot[0,73) \cup \{91\}$ | **21** | 22 | 1 | `r8` (A & B) + `r9dp` | New sum-blocking centres for $[0,73)$ (completing all 8 centres) |

Combined with the 6 classical small sizes ($5, 11, 13, 14, 15, 16$) and the 25 sizes above $16$ exhibited in `backlands420/erdos-201-separations` ($26, 27, 30\text{--}38, 40\text{--}46, 54, 55, 58, 59, 63, 74, 75$), this brings the set of known deficient sizes to **35 total** (**29 above 16**):

$$\{5, 11, 13, 14, 15, 16,\; 26, 27, 30\text{--}38, 40\text{--}46, 54, 55, 58, 59, \mathbf{60}, 63, \mathbf{64}, 74, 75, \mathbf{76}, \mathbf{77}\}.$$

### B. Exact 22-Set Classification of $2\cdot[0,73) \cup C$ & Non-Blockedness of $Q_{77}$

Full proofs are in [`docs/THEOREMS.md`](docs/THEOREMS.md).

1. **Exact sum-blocking centres of $[0,73)$:** An odd integer $c$ satisfies $f(2\cdot[0,73) \cup \{c\}) = 21$ if and only if
   $$c \in S_{73} := \{53, 61, 69, 71, 73, 75, 83, 91\}.$$
   For every other odd $c \in [1, 143]$, [`data/m73_sumblock.json`](data/m73_sumblock.json) contains an explicit 3-AP-free 21-subset $W \subset [0,73)$ avoiding pair-sum $c$ (so $2W \cup \{c\}$ is a 3-AP-free 22-subset); odd $c \notin [1, 143]$ are settled unconditionally by Lemma 2.
2. **Exact 22-set classification (Theorem 4):** Across all finite sets $C$ of odd integers, $f(2\cdot[0,73) \cup C) = 21$ holds for **exact count 22 sets $C$**:
   - $\emptyset$ (1 set),
   - singletons $\{c\}$ for $c \in S_{73}$ (8 sets),
   - 8 pairs: $\{61,73\}, \{69,71\}, \{69,73\}, \{69,75\}, \{71,73\}, \{71,75\}, \{71,83\}, \{73,75\}$,
   - 4 triples: all 3-element subsets of $\{69,71,73,75\}$,
   - 1 quadruple: $Q = \{69,71,73,75\}$.
   Every other odd set $C$ satisfies $f(2\cdot[0,73) \cup C) \ge 22$ with an explicit verified 3-AP-free 22-subset ([`data/m73_multisum_same_mod4.jsonl`](data/m73_multisum_same_mod4.jsonl), [`data/m73_multisum_mixed.jsonl`](data/m73_multisum_mixed.jsonl)).
3. **Sharp termination at $N = 77$:** $Q_{77} = 2\cdot[0,73) \cup Q$ has **0 blocked points** — [`data/q77_unblocked.json`](data/q77_unblocked.json) certifies all 356 window points $q \in [-144, 288] \setminus Q_{77}$ with 55 explicit 3-AP-free 21-subsets $W \subset Q_{77}$ such that $W \cup \{q\}$ is 3-AP-free.
4. **Public 75-point host extension:** $P_{75}$ (`backlands420`'s 75-point set) has blocked point $2$, giving $P_{75} \cup \{2\} = 2\cdot([0,73)\cup\{74\}) \cup \{73,75\}$ ($N=76, f=21$, lying outside the pure $2\cdot[0,73)\cup C$ family); 368 of its 370 window points are certified unblocked in [`data/p75_blocked.json`](data/p75_blocked.json) and 1 point (`146`) remains undecided.

### C. Complete $m = 81$ Sum-Blocking Impossibility

No odd integer $c$ is sum-blocking for $[0, 81)$. [`data/m81_refutations.txt`](data/m81_refutations.txt) provides 976 explicit 3-AP-free 22-subsets of $[0, 81)$ that collectively avoid every odd pair-sum $c \in \{1, 3, \dots, 159\}$. Combined with $R_3(81) = 22$ and $R_3(82) = 23$ (OEIS A003002), this proves $f(2\cdot[0,81) \cup \{c\}) = 23 = R_3(82)$ for every odd $c \in \mathbb{Z}$.

### D. Structural & Obstruction Theorems

Proved in [`docs/THEOREMS.md`](docs/THEOREMS.md) and checked on values/small cases by `verify.py`:

- **Plateau shape & blocked-extension chains:** On every plateau of $R_3$, deficient sizes form an initial segment; lag $\ge 2$ occurs iff a blocked-extension chain crosses at least two increment sizes of $R_3$.
- **Excess & lag-3 threshold:** Defining $M(a) = \max\{|A| : f(A) \le a\}$, $I(a) = s_{a+1}-1$, and $X(a) = M(a) - I(a)$, lag $\ge j$ at the $k$-th increment size $s_k$ holds iff $X(k-j) \ge s_k - s_{k-j+1} + 1$. Also $M(a) \le a(a+1)/2$. Against the OEIS A003002 table and all 35 known deficient sizes, the **nearest open lag-3 target** is $N = 41$ with $f \le 13$ (gap 3 above the largest known 13-host of size 38; the only other gap-3 entry, $N=14$ with $f \le 5$, is excluded by $G_3(14) = 7$).
- **Lift obstruction (via Roth's theorem):** For any admissible residue set $T \bmod M$ ($r_1 + r_3 \equiv 2r_2 \pmod M \Rightarrow r_1 = r_2 = r_3$), $f(M\cdot A + T) = |T|\cdot f(A)$. Since $R_3(n)/n \to 0$ (Roth 1953), lifts of any fixed host are deficient at finitely many sizes only. Likewise, the Cantor-scale unique-maximizer mechanism $C_k$ produces deficient sizes for finitely many $k$ only (by Behrend's bound).
- **Direct-sum & admissible residue-union obstruction through $N = 211$:** With defect $D(N, M) = R_3(N) + R_3(M) - R_3(N+M) \ge 0$, far direct sums and admissible residue unions satisfy $\mathrm{lag}(A \cup (B+t)) = \mathrm{lag}(A) + \mathrm{lag}(B) - D(N, M)$. Across all multisets of $\ge 2$ known deficient hosts (out of all 35 sizes) with total size $\le 211$, the maximum achievable lag is **0** (attained at $N = 16$). Direct sums of the $N = 41$ lag-2 host with an extremal $M$-host are deficient only at $M = 1$ for all $1 \le M \le 170$.
- **Coupled-union lag identity:** For arbitrary finite $A, B \subset \mathbb{Z}$ and shift $t$, with $U = A \cup (B+t)$, overlap $k = |A \cap (B+t)|$, cross-loss $c = f(A) + f(B) - f(U) \ge 0$, and $i = R_3(N+M) - R_3(N+M-k)$:
  $$\mathrm{lag}(U) = \mathrm{lag}(A) + \mathrm{lag}(B) - D(N, M) + c - i.$$
  Two-sided parity sets $2A \cup (2B+1)$ are coupled unions (not direct sums). To beat the direct-sum obstruction and reach lag $\ge 2$ from two lag-1 hosts, coupling must achieve $c \ge D(N, M) + i$.
- **Refutation of naive defect-implies-deficiency:** $R_3(2N) < 2R_3(N)$ does **not** imply $G_3(2N) < R_3(2N)$ (counterexamples $N = 2$ and $N = 4$).

---

## 3. Evidence Summary & Trusted Base

| Result | Verification Level | Trusted Base / Notes |
|---|---|---|
| Headline deficient sizes $N = 60, 64, 76, 77$ and $N = 41$ lag-2 hosts | `computer-assisted-independent` (two independent C solvers `r8` + `r9dp`, CI-replayed, cross-family blind-reviewed) | GCC/Clang compiler, `src/r8.c` & `src/r9dp.c`, OEIS A003002 values $R_3(N)$ (independently recomputed on $0..80$). Every lower-bound witness of size $f$ is verified directly by `verify.py`. |
| $m = 81$ impossibility (all 80 odd centres) & $Q_{77}$ non-blockedness (all 356 window points) | `certificate-verified` (pure Python `verify.py`, deterministic) | Every refuting 22-subset of $[0,81)$ and every settling 21-subset of $Q_{77}$ is explicitly checked by `verify.py` (plus $R_3(81)=22, R_3(82)=23$). |
| $m = 73$ exact 22-set classification (Theorem 4): positive refutations (64 singletons + 140 free subsets) | `certificate-verified` (pure Python `verify.py`) | Explicit 3-AP-free 22-subsets checked directly by `verify.py`. |
| $m = 73$ exact 22-set classification: negative half (8 sum-blocking centres + 14 `none` subsets) | `computer-assisted-shared-tcb` (`r9dp` constrained search, blind-reviewed) | Single program `r9dp.c` (`selftest9` covers `rec_avoid`/`rec_sum` on 22,656 small decisions; `rec_multi` is not covered by `selftest9`, though $Q_{77}$, its 4 triples, and 8 singletons are independently confirmed). |
| Structural prose theorems & table obstructions through $N = 211$ | `claimed-ai-reviewed` (elementary prose proofs + exact Python/C checks, blind-reviewed; not yet Lean-formalized or human-refereed) | Standard definitions + Roth (1953) for lift finiteness + Behrend (1946) for Cantor finiteness + `yaser92/erdos-201` ($G_3(14..16)=7$) for the $a=5$ lag-3 exclusion + OEIS A003002 for $R_3(0..211)$. |

---

## 4. What Is Not Claimed

- **Erdős Problem #201(ii) remains OPEN:** neither $\lim_{N\to\infty} R_3(N)/G_3(N) = 1$ nor the weaker question whether $G_3(N) < R_3(N)$ holds for infinitely many $N$ is settled.
- **No lag-3 host is found:** the largest verified lag remains $2$ (at $N = 41$).
- **No deficient size $> 77$ is claimed:** whether $N = 71, 78, 79, 80, 81, 82$ are deficient remains open.
- **No priority on $G_3(41) \le 14$:** `backlands420/erdos-201-separations` publicly exhibited a 41-point lag-2 witness (diameter 68) on 2026-12-22 before our dilated-interval witnesses (diameter 76) were found.
- **No Lean 4 formalization yet:** unlike [`rolottr/erdos-201-three-ap-ratio`](https://github.com/rolottr/erdos-201-three-ap-ratio), the proofs and C solver exhaustions in this repository are not formalized in Lean 4.

---

## 5. Prior Work (Rechecked 2026-12-23)

Rechecked live on 2026-12-23 across `erdosproblems.com/201`, `teorth/erdosproblems`, `erdosproblems.ai/problems/201`, `erdosproblemaday.com/problem/201`, `lefttosolve.com`, `google-deepmind/formal-conjectures` (files and open PRs), `BoltonBailey/formal-conjectures-ai-review` (audits and open PRs), GitHub repository/code search, Palomar Registry, arXiv, Zenodo, and OEIS (`A003002`–`A003005`). No earlier public claim of deficient sizes $N \in \{60, 64, 76, 77\}$, the exact 22-set classification of $2\cdot[0,73)\cup C$, $m = 81$ impossibility, or the coupled-union/residue-union obstructions through $N = 211$ was found on 2026-12-23 in these sources.

- **[`backlands420/erdos-201-separations`](https://github.com/backlands420/erdos-201-separations)** (2026-12-22, commit `546ab1c2e9`): exhibits 25 deficient sizes above $16$ ($26, 27, 30\text{--}38, 40\text{--}46, 54, 55, 58, 59, 63, 74, 75$; max $N = 75$) and the first public lag-2 host at $N = 41$. Our $N = 60, 64$ hosts and $P_{75}\cup\{2\}$ extend three of its baseline hosts (`data/public_sets.json`), and our suffix-DP solver `r9dp.c` implements the same DP recurrence described in its `check.js` (written independently in C).
- **[`backlands420/erdos-201-four-term`](https://github.com/backlands420/erdos-201-four-term)** (2026-12-22): explicit $N$ with $G_4(N) < R_4(N)$ for 4-term progressions ($k = 4$, orthogonal to $k = 3$).
- **[`yaser92/erdos-201`](https://github.com/yaser92/erdos-201)** (2026-12-19, `PALOMAR-2026-12-19-000281`): Lean 4 formalization proving exact values $G_3(14) = G_3(15) = G_3(16) = 7$. Cited in Proposition 2 to exclude the $a = 5$ lag-3 target.
- **[`rolottr/erdos-201-three-ap-ratio`](https://github.com/rolottr/erdos-201-three-ap-ratio)** (2026-12-20, `PALOMAR-2026-12-22-000042`): our orthogonal Lean 4 proof of the uniform lower bounds $G_3(N)/R_3(N) \ge 1242209/5120000$ and $31/128$ for all $N \in \mathbb{N}$.
- **[`GurdjieffTrader/lean-aportes`](https://github.com/GurdjieffTrader/lean-aportes)** (2026-12-20, `PALOMAR-2026-12-20-000147`): Lean 4 formalization of the Komlós–Sulyok–Szemerédi comparison ($R_k(N) \le 64 G_k(N)$).
- **OEIS [`A003002`](https://oeis.org/A003002)**: exact values of $R_3(n)$ for $0 \le n \le 211$ (bundled in [`data/r3_table_211.txt`](data/r3_table_211.txt); values $0 \le n \le 80$ independently recomputed by our solvers).
- **Classical literature:** Behrend (1946), Roth (1953), Riddell (1969), Abbott–Liu–Riddell (1974), Komlós–Sulyok–Szemerédi (1975), Erdős–Graham (1979, 1980), Abbott (1990), Semchankau (2017, arXiv:2010.04490).

---

## 6. How to Verify

### Fast deterministic verification (`< 2 s`, Python 3 standard library only)

```sh
python3 verify.py --self-test
python3 verify.py
```

`verify.py --self-test` verifies all 11 planted-fault negative controls (`SELF_TEST_PASS plants=11/11`, `CONTROL_OK`). `verify.py` verifies every headline host and 3-AP-free witness in `data/sets.json`, all 64 singleton refutations and 140 free-subset refutations of the $m=73$ 22-set classification, all 356 window-point settling sets of $Q_{77}$, all 80 odd-centre refutations at $m=81$, all exact table theorems through $N = 211$, and small-case brute-force tests of Lemmas 1, 3, 8, 10, and 11.

### Independent C exact solver replay (also runs automatically in `.github/workflows/verify.yml`)

```sh
mkdir -p build
gcc -O3 src/r8.c -o build/r8 -lm
gcc -O3 src/r9dp.c -o build/r9dp -lm
gcc -O3 src/r9res.c -o build/r9res -lm

# Solver self-tests and structural census
./build/r9dp selftest 300
./build/r9dp selftest9 300
./build/r9res data/r3_table_211.txt

# Example: independently verify Q_77 (N = 77, f = 21) via suffix DP (~45-90 s)
python3 -c 'import json; h=[x for x in json.load(open("data/sets.json"))["hosts"] if x["id"]=="n77_q77"][0]; print(",".join(map(str,h["host"])))' | ./build/r9dp
```

---

## 7. AI Involvement

- **Proof discovery, C solvers, and Python verification:** GLM-family research agent (iterative search, theorem discovery, independent C implementations `r8.c`, `r9dp.c`, `r9res.c`, and certificate packaging).
- **Independent cross-family blind review:** Gemini-family adversarial blind reviewer reviewed the frozen packets for Rounds 7, 8, and 9 across multiple revision cycles, re-executing Gate-0 checks and auditing proofs/hygiene until every blocking and non-blocking finding was closed (`NO OBJECTION FOUND` on Round 7 v3, Round 8 v2, and Round 9 v3).
- **Human review & authorization:** Scope, prior-work review, and publication authorized by Nicolas Fernando Martini (`rolottr`). No independent human mathematician has refereed the prose proofs yet.

---

## 8. Citation & License

See [`CITATION.cff`](CITATION.cff) and [`LICENSE`](LICENSE) (Apache-2.0).
