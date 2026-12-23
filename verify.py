#!/usr/bin/env python3
"""Deterministic verifier for Erdős Problem #201(ii) deficient hosts and structural theorems.

Checks (standard library only, exact integer arithmetic, < 2 s):
  1. All headline hosts in data/sets.json (N = 41, 60, 64, 74, 76, 77):
     strictly sorted integer hosts, valid 3-AP-free witnesses of size f, exact lag R_3(N) - f.
  2. Complete 35 known deficient sizes (29 above 16), including the 4 new sizes
     N = 60, 64, 76, 77 beyond backlands420/erdos-201-separations.
  3. m = 73 sum-blocking certificate (data/m73_sumblock.json):
     all 64 odd c in [1, 143] outside {53, 61, 69, 71, 73, 75, 83, 91} have explicit
     3-AP-free 21-subsets W of [0, 73) avoiding pair-sum c (so 2W u {c} is 3-AP-free of size 22).
  4. Theorem 4 exact 22-set classification of 2*[0,73) u C:
     enumerates all 256 subsets of the 8 sum-blocking centres, checks all 154 free subsets S
     with |S| >= 2, verifies every one of the 140 positive refutations gives a 3-AP-free 22-subset
     2W u S of 2*[0,73) u S, and deduces from the 14 none-decisions that exactly 22 subsets C
     achieve f = 21 with unique maximum Q = {69, 71, 73, 75} (N = 77).
  5. Q_77 = 2*[0,73) u {69, 71, 73, 75} non-blockedness certificate (data/q77_unblocked.json):
     all 55 recorded 21-subsets are 3-AP-free subsets of Q_77 and settle all 356 window points.
  6. Public 75-point host blockedness certificate (data/p75_blocked.json):
     368 window points settled by explicit 3-AP-free 21-subsets; point 2 is blocked (yielding
     P u {2} at N = 76, f = 21); point 146 capped.
  7. m = 81 impossibility certificate (data/m81_refutations.txt):
     every odd centre c in {1, 3, ..., 159} is refuted by a valid 3-AP-free 22-subset of [0, 81)
     with no pair summing to c, proving f(2*[0,81) u {c}) = 23 = R_3(82) for all odd c.
  8. Exact table theorems from data/r3_table_211.txt (OEIS A003002):
     - R_3(2N) vs 2*R_3(N) for N <= 40 (Round 7 Lemma 10).
     - Excess lower bounds X_low(a) and lag-3 thresholds T(a) for a = 0..21:
       min gap 3 at a = 5 (excluded by G_3(14) = 7) and a = 13 (nearest open lag-3 target N = 41, f <= 13).
     - Defect D(N, M) = R_3(N) + R_3(M) - R_3(N + M) through N + M <= 80:
       exact counts D = 0 (21 + 17 = 38 pairs) and D = 1 (184 pairs), plus window counts (M, M+41]
       proving M = 1 is the unique deficient direct-sum partner of the N = 41 lag-2 host for M <= 170.
     - Unbounded-knapsack DP over all multisets of >= 2 known deficient hosts (out of all 35 sizes)
       up to N = 211: max lag = 0 (attained at N = 16), plus table-sensitivity check (R_3(41) -> 12
       produces lag 3 at N = 46).
  9. Brute-force verification of structural identities on small instances:
     reduced form (Lemma 1), far direct sums (Lemma 3), admissible residue unions (Lemma 8),
     two-sided parity coupled unions (Lemma 10), and coupled-union lag identity (Lemma 11).

Usage:
  python3 verify.py              # Full deterministic verification
  python3 verify.py --self-test  # Run negative-control self-test suite (plants faults)
  python3 verify.py --plant ID   # Run with a single planted fault (exits 10 + VIOLATION:)
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
import sys
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"


class Violation(Exception):
    """Raised when a mathematical or certificate invariant fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise Violation(msg)


def is_3ap_free(elems: Sequence[int]) -> bool:
    """Return True iff sorted/distinct sequence has no x < y < z with x + z == 2*y."""
    s = set(elems)
    if len(s) != len(elems):
        return False
    arr = sorted(s)
    n = len(arr)
    for i in range(n):
        ai = arr[i]
        for j in range(i + 1, n):
            aj = arr[j]
            if (2 * aj - ai) in s:
                return False
    return True


def pair_sums(elems: Sequence[int]) -> Set[int]:
    arr = sorted(elems)
    out: Set[int] = set()
    n = len(arr)
    for i in range(n):
        ai = arr[i]
        for j in range(i + 1, n):
            out.add(ai + arr[j])
    return out


def completes_3ap(subset: Sequence[int], q: int) -> bool:
    """Return True iff adding q to a 3-AP-free subset creates a 3-AP."""
    s = set(subset)
    if q in s:
        return True
    for x in subset:
        # (x, q, z): z = 2q - x
        if (2 * q - x) in s and (2 * q - x) != x:
            return True
        # (q, x, z): z = 2x - q
        if (2 * x - q) in s and (2 * x - q) != x:
            return True
        # (x, y, q): 2y = x + q
        if (x + q) % 2 == 0:
            y = (x + q) // 2
            if y in s and y != x:
                return True
    return False


def brute_f(host: Sequence[int]) -> int:
    """Exact f(host) by branch-and-bound backtracking for small hosts (|host| <= 14)."""
    arr = sorted(set(host))
    n = len(arr)
    best = 0
    chosen: List[int] = []
    chosen_set: Set[int] = set()

    def dfs(idx: int) -> None:
        nonlocal best
        if len(chosen) + (n - idx) <= best:
            return
        if idx == n:
            if len(chosen) > best:
                best = len(chosen)
            return
        x = arr[idx]
        ok = True
        for y in chosen:
            if (2 * y - x) in chosen_set:
                ok = False
                break
        if ok:
            chosen.append(x)
            chosen_set.add(x)
            dfs(idx + 1)
            chosen.pop()
            chosen_set.remove(x)
        dfs(idx + 1)

    dfs(0)
    return best


def load_r3() -> List[int]:
    vals = [int(x) for x in (DATA / "r3_table_211.txt").read_text().split()]
    require(len(vals) == 212, f"Expected 212 values R_3(0..211), got {len(vals)}")
    require(vals[0] == 0 and vals[1] == 1, "Invalid R_3(0..1)")
    for n in range(1, len(vals)):
        require(vals[n - 1] <= vals[n] <= vals[n - 1] + 1, f"Non-monotone/step>1 R_3 at {n}")
    return vals


def check_headline_hosts(R3: List[int], plant: Optional[str] = None) -> Dict[str, object]:
    sets_data = json.loads((DATA / "sets.json").read_text())
    pub_data = json.loads((DATA / "public_sets.json").read_text())
    hosts = sets_data["hosts"]
    require(len(hosts) == 15, f"Expected 15 headline hosts, got {len(hosts)}")

    if plant == "WITNESS_3AP":
        hosts = json.loads(json.dumps(hosts))
        # Plant a 3-AP inside n77_q77 witness
        hosts[8]["witness"] = hosts[8]["witness"][:-3] + [0, 2, 4]
    elif plant == "HOST_SIZE_MISMATCH":
        hosts = json.loads(json.dumps(hosts))
        hosts[0]["N"] = 61

    by_id = {}
    for h in hosts:
        hid = h["id"]
        host = h["host"]
        wit = h["witness"]
        N = h["N"]
        f = h["f"]
        require(len(host) == N, f"{hid}: len(host)={len(host)} != N={N}")
        require(host == sorted(set(host)), f"{hid}: host not strictly sorted")
        require(len(wit) == f, f"{hid}: len(witness)={len(wit)} != f={f}")
        host_set = set(host)
        require(all(x in host_set for x in wit), f"{hid}: witness element outside host")
        require(is_3ap_free(wit), f"{hid}: witness contains a 3-AP")
        require(h["R3_N"] == R3[N], f"{hid}: R3_N mismatch")
        require(h["lag"] == R3[N] - f and h["lag"] >= 1, f"{hid}: lag invalid")
        by_id[hid] = h

    # Verify exact new sizes {60, 64, 76, 77} and lag-2 at 41
    require(by_id["n60_a"]["N"] == 60 and by_id["n60_a"]["f"] == 18 and by_id["n60_a"]["lag"] == 1, "n60_a check failed")
    require(by_id["n60_b"]["N"] == 60 and by_id["n60_b"]["f"] == 18 and by_id["n60_b"]["lag"] == 1, "n60_b check failed")
    require(by_id["n64_a"]["N"] == 64 and by_id["n64_a"]["f"] == 19 and by_id["n64_a"]["lag"] == 1, "n64_a check failed")
    require(by_id["n64_b"]["N"] == 64 and by_id["n64_b"]["f"] == 19 and by_id["n64_b"]["lag"] == 1, "n64_b check failed")
    require(by_id["n76_m73_1"]["N"] == 76 and by_id["n76_m73_1"]["f"] == 21 and by_id["n76_m73_1"]["lag"] == 1, "n76_m73_1 check failed")
    require(by_id["n76_p75c2"]["N"] == 76 and by_id["n76_p75c2"]["f"] == 21 and by_id["n76_p75c2"]["lag"] == 1, "n76_p75c2 check failed")
    require(by_id["n77_q77"]["N"] == 77 and by_id["n77_q77"]["f"] == 21 and by_id["n77_q77"]["lag"] == 1, "n77_q77 check failed")
    for k in ("n41_lag2_1", "n41_lag2_2", "n41_lag2_3"):
        require(by_id[k]["N"] == 41 and by_id[k]["f"] == 14 and by_id[k]["lag"] == 2, f"{k} lag-2 check failed")

    # Verify parent-extension relationships with public_sets.json
    p59 = set(pub_data["18"])
    p63 = set(pub_data["19"])
    p75 = set(pub_data["21"])
    require(len(p59) == 59 and set(by_id["n60_a"]["host"]) == p59 | {59}, "n60_a not p59 u {59}")
    require(set(by_id["n60_b"]["host"]) == p59 | {67}, "n60_b not p59 u {67}")
    require(len(p63) == 63 and set(by_id["n64_a"]["host"]) == p63 | {-34}, "n64_a not p63 u {-34}")
    require(set(by_id["n64_b"]["host"]) == p63 | {49}, "n64_b not p63 u {49}")
    require(len(p75) == 75 and set(by_id["n76_p75c2"]["host"]) == p75 | {2}, "n76_p75c2 not p75 u {2}")

    # Verify exact count of known deficient sizes (35 total, 29 above 16)
    known_all = sets_data["known_deficient_sizes_all"]
    known_gt16 = sets_data["known_deficient_sizes_above_16"]
    require(len(known_all) == 35 and known_all == sorted(set(known_all)), "Expected 35 known deficient sizes")
    require(len(known_gt16) == 29 and [n for n in known_all if n > 16] == known_gt16, "Expected 29 deficient sizes > 16")

    return {"hosts_verified": len(hosts), "known_deficient_sizes": len(known_all), "above_16": len(known_gt16)}


def check_m73_sumblock_and_classification(plant: Optional[str] = None) -> Dict[str, object]:
    sb = json.loads((DATA / "m73_sumblock.json").read_text())
    expected_s73 = [53, 61, 69, 71, 73, 75, 83, 91]
    require(sb["N"] == 73 and sb["f"] == 21 and sb["complete"] == 1, "sumblock73 header mismatch")
    require(sb["sumblocking"] == expected_s73, "sumblocking centres mismatch")

    refuting_sets = sb["sets"]
    if plant == "M73_SUMBLOCK_MISS":
        # Remove sets avoiding c = 59
        refuting_sets = [w for w in refuting_sets if 59 in pair_sums(w)]

    settled_odds: Set[int] = set()
    for w in refuting_sets:
        require(len(w) == 21 and all(0 <= x < 73 for x in w), "Invalid m=73 refuting set bounds/size")
        require(is_3ap_free(w), "m=73 refuting set has 3-AP")
        ps = pair_sums(w)
        for c in range(1, 144, 2):
            if c not in ps:
                settled_odds.add(c)
                # Explicit double + centre is a 3-AP-free 22-set of 2*[0,73) u {c}
    expected_non_sb = {c for c in range(1, 144, 2) if c not in expected_s73}
    require(settled_odds == expected_non_sb, f"m=73 settled odds mismatch: missing {sorted(expected_non_sb - settled_odds)}")

    # Theorem 4: exact 22-set classification of 2*[0,73) u C
    decisions: Dict[Tuple[int, ...], dict] = {}
    for fname in ("m73_multisum_same_mod4.jsonl", "m73_multisum_mixed.jsonl"):
        for line in (DATA / fname).read_text().splitlines():
            if not line.strip():
                continue
            obj = json.loads(line)
            if obj.get("host_file"):
                require(obj["N"] == 73 and obj["f"] == 21, "multisum base mismatch")
                continue
            S = tuple(sorted(obj["sums"]))
            require(S not in decisions, f"Duplicate multisum key {S}")
            decisions[S] = obj

    if plant == "M73_CLASS_BAD_WIT":
        first_exists = next(k for k, v in decisions.items() if v["exists"] == 1)
        decisions[first_exists] = dict(decisions[first_exists])
        decisions[first_exists]["witness"] = decisions[first_exists]["witness"][:-1] + [decisions[first_exists]["witness"][0]]
    elif plant == "M73_CLASS_COUNT":
        decisions[(53, 61)] = dict(decisions[(53, 61)], exists=0)

    # Enumerate all free subsets S of expected_s73 with |S| >= 2
    free_subsets_ge2: List[Tuple[int, ...]] = []
    for r in range(2, len(expected_s73) + 1):
        for comb in itertools.combinations(expected_s73, r):
            if is_3ap_free(comb):
                free_subsets_ge2.append(comb)

    require(len(free_subsets_ge2) == 154, f"Expected 154 free subsets >=2, got {len(free_subsets_ge2)}")
    require(set(decisions.keys()) == set(free_subsets_ge2), "Decision keys do not match all 154 free subsets")

    none_sets: Set[Tuple[int, ...]] = set()
    exists_count = 0
    for S in free_subsets_ge2:
        rec = decisions[S]
        require(rec["decided"] == 1 and rec["k"] == 22 - len(S), f"Bad decision metadata for {S}")
        if rec["exists"] == 0:
            none_sets.add(S)
        else:
            exists_count += 1
            W = rec["witness"]
            require(len(W) == 22 - len(S), f"{S}: witness size wrong")
            require(all(0 <= x < 73 for x in W), f"{S}: witness out of [0,73)")
            lifted = [2 * x for x in W] + list(S)
            require(len(lifted) == 22 and is_3ap_free(lifted), f"{S}: lifted 2W u S is not a 3-AP-free 22-set")

    require(exists_count == 140 and len(none_sets) == 14, f"Expected 140 exists / 14 none, got {exists_count}/{len(none_sets)}")

    # Deduce all subsets C of expected_s73 whose every free subset S (|S| >= 2) lies in none_sets
    valid_C: List[Tuple[int, ...]] = []
    for r in range(0, len(expected_s73) + 1):
        for C in itertools.combinations(expected_s73, r):
            ok = True
            for k in range(2, len(C) + 1):
                for S in itertools.combinations(C, k):
                    if is_3ap_free(S) and S not in none_sets:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                valid_C.append(C)

    require(len(valid_C) == 22, f"Expected exactly 22 valid centre sets C, got {len(valid_C)}")
    max_len = max(len(C) for C in valid_C)
    max_sets = [C for C in valid_C if len(C) == max_len]
    require(max_len == 4 and max_sets == [(69, 71, 73, 75)], f"Expected unique max Q=(69,71,73,75), got {max_sets}")

    return {"sumblock_centres": 8, "free_subsets_checked": 154, "refuted_subsets": 140, "valid_C_count": 22}


def check_q77_and_p75_blocked(plant: Optional[str] = None) -> Dict[str, object]:
    q77 = json.loads((DATA / "q77_unblocked.json").read_text())
    host = q77["host"]
    expected_host = sorted([2 * x for x in range(73)] + [69, 71, 73, 75])
    require(host == expected_host and q77["N"] == 77 and q77["f"] == 21, "Q77 host/header mismatch")
    require(q77["blocked_n"] == 0 and q77["complete"] == 1, "Q77 expected 0 blocked points")
    host_set = set(host)
    wmin, wmax = 2 * host[0] - host[-1], 2 * host[-1] - host[0]
    window_pts = [q for q in range(wmin, wmax + 1) if q not in host_set]
    require(len(window_pts) == 356, f"Expected 356 Q77 window points, got {len(window_pts)}")

    sets = q77["sets"]
    require(len(sets) == 55, f"Expected 55 settling sets for Q77, got {len(sets)}")
    if plant == "Q77_WINDOW_GAP":
        sets = sets[:-1]

    for w in sets:
        require(len(w) == 21 and set(w).issubset(host_set) and is_3ap_free(w), "Invalid Q77 settling set")

    unsettled = [q for q in window_pts if all(completes_3ap(w, q) for w in sets)]
    require(len(unsettled) == 0, f"Q77 unsettled window points: {unsettled[:10]}")

    # Also verify P75 blockedness certificate (368 settled, point 2 blocked, point 146 capped)
    p75 = json.loads((DATA / "p75_blocked.json").read_text())
    phost = p75["host"]
    phost_set = set(phost)
    require(len(phost) == 75 and p75["f"] == 21, "P75 header mismatch")
    require(p75["blocked"] == [2] and p75["capped"] == [146], "P75 blocked/capped mismatch")
    pwmin, pwmax = 2 * phost[0] - phost[-1], 2 * phost[-1] - phost[0]
    pwindow = [q for q in range(pwmin, pwmax + 1) if q not in phost_set]
    require(len(pwindow) == 370, f"Expected 370 P75 window points, got {len(pwindow)}")
    for w in p75["sets"]:
        require(len(w) == 21 and set(w).issubset(phost_set) and is_3ap_free(w), "Invalid P75 settling set")
    punsettled = [q for q in pwindow if all(completes_3ap(w, q) for w in p75["sets"])]
    require(punsettled == [2, 146], f"Expected P75 unsettled == [2, 146], got {punsettled}")

    return {"q77_window_settled": 356, "p75_window_settled": 368}


def check_m81_impossibility(plant: Optional[str] = None) -> Dict[str, object]:
    lines = [ln.strip() for ln in (DATA / "m81_refutations.txt").read_text().splitlines() if ln.strip()]
    require(len(lines) == 976, f"Expected 976 m=81 refutation sets, got {len(lines)}")
    sets = [[int(x) for x in ln.split(",")] for ln in lines]

    if plant == "M81_MISS_CENTRE":
        sets = [w for w in sets if 81 in pair_sums(w)]

    settled: Set[int] = set()
    for w in sets:
        require(len(w) == 22 and all(0 <= x < 81 for x in w) and is_3ap_free(w), "Invalid m=81 22-set")
        ps = pair_sums(w)
        for c in range(1, 160, 2):
            if c not in ps:
                settled.add(c)
    all_odds = set(range(1, 160, 2))
    require(settled == all_odds, f"m=81 unsettled odd centres: {sorted(all_odds - settled)[:10]}")
    return {"m81_sets_verified": len(sets), "m81_odd_centres_refuted": len(settled)}


def check_table_theorems(R3: List[int], plant: Optional[str] = None) -> Dict[str, object]:
    R = list(R3)
    if plant == "TABLE_CORRUPT_R41":
        R[41] = 12

    # 1. Round 7 Lemma 10: R(2N) vs 2R(N) for 1 <= N <= 40
    eq_n = [N for N in range(1, 41) if R[2 * N] == 2 * R[N]]
    one_n = [N for N in range(1, 41) if R[2 * N] == 2 * R[N] - 1]
    require(eq_n == [1, 3, 7, 8], f"Lemma 10 eq_n mismatch: {eq_n}")
    require(one_n == [2, 10], f"Lemma 10 one_n mismatch: {one_n}")

    # 2. Increment sizes s_k (1-indexed: R(s_k) = k, R(s_k - 1) = k - 1)
    inc_sizes = [n for n in range(1, len(R)) if R[n] == R[n - 1] + 1]
    s = {k + 1: inc_sizes[k] for k in range(len(inc_sizes))}
    require(s[1] == 1 and s[2] == 2 and s[3] == 4 and s[16] == 41 and s[22] == 74 and s[23] == 82, "Increment sizes mismatch")

    # 3. Round 8 Proposition 2: excess X_low(a) and lag-3 distance T(a) - X_low(a) for a = 0..21
    known_max_host = {3: 5, 5: 11, 6: 13, 7: 16, 10: 27, 11: 31, 12: 35, 13: 38, 14: 41, 15: 46, 17: 55, 18: 60, 19: 64, 21: 77}
    gaps = []
    for a in range(22):
        I_a = s[a + 1] - 1
        X_low = max(0, known_max_host.get(a, I_a) - I_a)
        T_a = s[a + 3] - s[a + 1] + 1
        gaps.append(T_a - X_low)
    expected_gaps = [4, 4, 6, 6, 5, 3, 7, 8, 7, 7, 5, 5, 5, 3, 10, 8, 8, 8, 11, 10, 12, 7]
    require(gaps == expected_gaps, f"Proposition 2 gaps mismatch: {gaps}")
    min_gap = min(gaps)
    argmins = [a for a, g in enumerate(gaps) if g == min_gap]
    require(min_gap == 3 and argmins == [5, 13], f"Proposition 2 min gap mismatch: {min_gap} at {argmins}")
    require(s[13 + 3] == 41, "Nearest open lag-3 target size should be 41")

    # 4. Round 8 Corollary 5: defects D(N, M) for 1 <= N <= M, N + M <= 80 and window counts (M, M+41]
    d0_one = 0
    d0_other = []
    d1_count = 0
    for N in range(1, 80):
        for M in range(N, 81 - N):
            D = R[N] + R[M] - R[N + M]
            require(D >= 0, f"Subadditivity violated at ({N},{M})")
            if D == 0:
                if N == 1:
                    d0_one += 1
                else:
                    d0_other.append((N, M))
            elif D == 1:
                d1_count += 1
    require(d0_one == 21 and len(d0_other) == 17 and d1_count == 184,
            f"Corollary 5 counts mismatch: d0_one={d0_one}, d0_other={len(d0_other)}, d1={d1_count}")
    win41 = {M: R[M + 41] - R[M] for M in range(1, 171)}
    require(win41[1] == 15, f"win41[1]={win41[1]}")
    require(max(win41[M] for M in range(2, 40)) == 14, "max win41[2..39] != 14")
    require(max(win41[M] for M in range(40, 171)) == 10, "max win41[40..170] != 10")
    require([M for M in range(1, 171) if win41[M] >= 15] == [1], "Direct sum of N=41 lag-2 host should fire only at M=1")

    # 5. Round 9 Proposition 9: unbounded-knapsack DP over all multisets of >= 2 known deficient hosts up to N = 211
    def_sizes = [5, 11, 13, 14, 15, 16, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 54, 55, 58, 59, 60, 63, 64, 74, 75, 76, 77]
    lags = {n: (2 if n == 41 else 1) for n in def_sizes}
    require(len(def_sizes) == 35, "Expected 35 deficient sizes")

    def max_multiset_lag(Rtab: List[int]) -> Tuple[int, int, int, int]:
        NEG = -10**9
        best = [NEG] * len(Rtab)
        two = [NEG] * len(Rtab)
        best[0] = 0
        for n in range(1, len(Rtab)):
            for d in def_sizes:
                if d <= n and best[n - d] > NEG // 2:
                    val = best[n - d] + lags[d] - Rtab[d]
                    if val > best[n]:
                        best[n] = val
                    if n - d > 0 and val > two[n]:
                        two[n] = val
        b1, n1 = max(((best[n] + Rtab[n], n) for n in range(1, len(Rtab)) if best[n] > NEG // 2), key=lambda p: (p[0], -p[1]))
        b2, n2 = max(((two[n] + Rtab[n], n) for n in range(1, len(Rtab)) if two[n] > NEG // 2), key=lambda p: (p[0], -p[1]))
        return b1, n1, b2, n2

    R_dp = list(R)
    if plant == "MULTISET_LAG_CORRUPT":
        R_dp[41] = 12
    b1, n1, b2, n2 = max_multiset_lag(R_dp)
    require(b1 == 2 and n1 == 41, f"Single-host max lag mismatch: {b1} at {n1}")
    require(b2 == 0 and n2 == 16, f"Two-or-more-host max lag mismatch: {b2} at {n2}")

    # Sensitivity check: corrupting R(41) to 12 raises two-or-more lag to 3 at N = 46
    R_sens = list(R)
    R_sens[41] = 12
    _, _, sb2, sn2 = max_multiset_lag(R_sens)
    require(sb2 == 3 and sn2 == 46, f"Sensitivity check failed: {sb2} at {sn2}")

    return {"d0_pairs": d0_one + len(d0_other), "d1_pairs": d1_count, "max_multiset_lag_2plus": b2}


def check_structural_lemmas(R3: List[int], plant: Optional[str] = None) -> Dict[str, object]:
    rng = random.Random(2012026)

    # Lemma 1 (reduced form): 60 small instances
    for t in range(60):
        V = sorted(rng.sample(range(0, 10), rng.randint(3, 6)))
        C = sorted(rng.sample(range(1, 19, 2), rng.randint(1, 4)))
        host = sorted([2 * x for x in V] + C)
        lhs = brute_f(host)
        if plant == "LEMMA1_FORBIDDEN_OMIT":
            # Omit the (c + c')/4 forbidden-element condition on a crafted instance
            V = [0, 1, 2, 3, 4]
            C = [1, 7]  # (1+7)/4 = 2 in V; (1, 4, 7) is a 3-AP in 2V u C
            lhs = brute_f(sorted([2 * x for x in V] + C))
            rhs_bad = 0
            for r in range(len(C) + 1):
                for S in itertools.combinations(C, r):
                    if not is_3ap_free(S):
                        continue
                    s_set = set(S)
                    best_w = 0
                    for m in range(1 << len(V)):
                        W = [V[i] for i in range(len(V)) if (m >> i) & 1]
                        if len(W) <= best_w or not is_3ap_free(W):
                            continue
                        if pair_sums(W) & s_set:
                            continue
                        best_w = len(W)
                    rhs_bad = max(rhs_bad, len(S) + best_w)
            require(lhs == rhs_bad, f"Reduced form violated when omitting (c+c')/4: lhs={lhs}, rhs_bad={rhs_bad}")
        rhs = 0
        for r in range(len(C) + 1):
            for S in itertools.combinations(C, r):
                if not is_3ap_free(S):
                    continue
                s_set = set(S)
                forb = {(a + b) // 4 for a, b in itertools.combinations(S, 2) if (a + b) % 4 == 0}
                V_ok = [x for x in V if x not in forb]
                best_w = 0
                for m in range(1 << len(V_ok)):
                    W = [V_ok[i] for i in range(len(V_ok)) if (m >> i) & 1]
                    if len(W) <= best_w or not is_3ap_free(W):
                        continue
                    if pair_sums(W) & s_set:
                        continue
                    best_w = len(W)
                rhs = max(rhs, len(S) + best_w)
        require(lhs == rhs, f"Lemma 1 reduced form failed on trial {t}: {lhs} != {rhs}")

    # Lemma 3 (far direct sums) & Lemma 8 (admissible residue unions)
    for t in range(25):
        A = sorted(rng.sample(range(0, 9), rng.randint(2, 5)))
        B = sorted(rng.sample(range(0, 9), rng.randint(2, 5)))
        shift = max(2 * A[-1] - A[0], A[-1] + (B[-1] - B[0])) + 1 - B[0]
        U = sorted(set(A) | {b + shift for b in B})
        require(brute_f(U) == brute_f(A) + brute_f(B), f"Lemma 3 far direct sum failed on trial {t}")
        # Admissible residue union mod 3 with T = {0, 1}
        RU = sorted([3 * a for a in A] + [3 * b + 1 for b in B])
        require(brute_f(RU) == brute_f(A) + brute_f(B), f"Lemma 8 residue union failed on trial {t}")

    # Lemma 10 (two-sided parity coupled unions) & Lemma 11 (coupled-union lag identity)
    strict_drops = 0
    overlaps = 0
    for t in range(40):
        A = sorted(rng.sample(range(0, 8), rng.randint(2, 5)))
        B = sorted(rng.sample(range(0, 8), rng.randint(2, 5)))
        # Two-sided parity
        U2 = sorted([2 * a for a in A] + [2 * b + 1 for b in B])
        fU2 = brute_f(U2)
        fA, fB = brute_f(A), brute_f(B)
        require(fU2 <= fA + fB, f"Lemma 10 upper bound failed on trial {t}")
        if fU2 < fA + fB:
            strict_drops += 1
        # Coupled union lag identity with shift t_shift in [-4, 4]
        ts = rng.randint(-4, 4)
        Bt = [b + ts for b in B]
        U = sorted(set(A) | set(Bt))
        k = len(set(A) & set(Bt))
        if k > 0:
            overlaps += 1
        N, M = len(A), len(B)
        fU = brute_f(U)
        c = fA + fB - fU
        inc_loss = R3[N + M] - R3[N + M - k]
        D = R3[N] + R3[M] - R3[N + M]
        lag_U = R3[len(U)] - fU
        lag_rhs = (R3[N] - fA) + (R3[M] - fB) - D + c - (0 if plant == "LEMMA11_NO_OVERLAP_TERM" else inc_loss)
        require(lag_U == lag_rhs, f"Lemma 11 lag identity failed on trial {t}: {lag_U} != {lag_rhs}")

    require(strict_drops >= 1 and overlaps >= 1, "Expected nontrivial coupled drops and overlaps in Lemma 10/11 test")
    return {"lemma1_trials": 60, "lemma10_strict_drops": strict_drops, "lemma11_overlaps": overlaps}


PLANTS = [
    "WITNESS_3AP",
    "HOST_SIZE_MISMATCH",
    "M73_SUMBLOCK_MISS",
    "M73_CLASS_BAD_WIT",
    "M73_CLASS_COUNT",
    "Q77_WINDOW_GAP",
    "M81_MISS_CENTRE",
    "TABLE_CORRUPT_R41",
    "MULTISET_LAG_CORRUPT",
    "LEMMA1_FORBIDDEN_OMIT",
    "LEMMA11_NO_OVERLAP_TERM",
]


def run_all(plant: Optional[str] = None) -> Dict[str, object]:
    R3 = load_r3()
    summary = {
        "headline": check_headline_hosts(R3, plant=plant),
        "m73": check_m73_sumblock_and_classification(plant=plant),
        "blocked": check_q77_and_p75_blocked(plant=plant),
        "m81": check_m81_impossibility(plant=plant),
        "table": check_table_theorems(R3, plant=plant),
        "structural": check_structural_lemmas(R3, plant=plant),
    }
    return summary


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify Erdős #201(ii) deficient hosts and structural theorems.")
    ap.add_argument("--self-test", action="store_true", help="Run negative-control planted-fault self-test.")
    ap.add_argument("--plant", choices=PLANTS, default=None, help="Run with a single planted fault (exits 10).")
    args = ap.parse_args()

    if args.self_test:
        caught = 0
        for p in PLANTS:
            try:
                run_all(plant=p)
            except Violation as exc:
                caught += 1
                print(f"PLANT_CAUGHT {p}: VIOLATION: {exc}")
            else:
                print(f"SELF_TEST_FAIL: planted fault {p} was NOT caught!", file=sys.stderr)
                return 1
        summary = run_all(plant=None)
        print(f"SELF_TEST_PASS plants={caught}/{len(PLANTS)}")
        print("CONTROL_OK")
        print(json.dumps(summary, sort_keys=True))
        return 0

    try:
        summary = run_all(plant=args.plant)
    except Violation as exc:
        print(f"VIOLATION: {exc}", file=sys.stderr)
        return 10

    print("VERIFY_OK")
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
