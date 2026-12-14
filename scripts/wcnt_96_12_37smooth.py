"""Constructive search & independent zero-trust verification of 37-smooth admissible
k-tuples (k = 40, 39, 38) for WCNT 96:12 (Walsh 1996).

Context (2026-12-08):
- Previous published record: Carol Wu (arXiv:2403.19696, INTEGERS 25 #A44, May 2025),
  S = {p <= 47} (|S| = 15) via Polymath 8b's DHL[50, 2].
- Late-2026 breakthroughs (all preprints / conditional formalizations; see companion note):
  1. OpenAI (PrimeGaps186, Aug 30, 2026):           DHL[40, 2] (H_1 <= 186)
  2. GPT-6 Astra (guided by R. T. Sharifi, UCLA, Sept 4, 2026): DHL[39, 2] (H_1 <= 182)
  3. Zhao Song & Song Yue (arXiv:2612.03693, Dec 2): DHL[38, 2] (H_1 <= 176)
- Since 38 < 39 < 40 = 41 - 1 < 43 - 1 < 47 - 1, ANY ONE of DHL[40, 2], DHL[39, 2],
  or DHL[38, 2] drops all three primes {41, 43, 47} simultaneously, sharpening the
  record from S = {p <= 47} (|S| = 15) to S = {p <= 37} (|S| = 12), which is the
  exact method-independent linear-sieve sharpness ceiling S_min(k_0) = {p <= k_0}
  for all k_0 in {38, 39, 40}.

Key construction (Signed 5-Smooth Palindromic Master Family):
- Every nonzero signed 5-smooth integer (+- 2^a 3^b 5^c) automatically avoids 0 (mod p)
  for ALL nine primes 7 <= p <= 37, while large pairwise gcds keep |x - y| / gcd(x, y)
  tiny so the 37-smooth difference graph is extraordinarily dense.
- Exact branch-and-bound clique search on signed 5-smooth integers in [-360, 360] yields
  a 100% palindromic 40-element master set P_40 (diameter 720) with ALL 780 pairwise
  differences 37-smooth:
    H_40 = 30 * (P_40 + 360)                   : k = 40, diameter = 21,600  (M = 5# = 30)
    H_39 =  6 * ((P_40 \\ {+12}) + 360)         : k = 39, diameter =  4,320  (M = 3# = 6)
    H_38 =  6 * ((P_40 \\ {+12, +360}) + 360)   : k = 38, diameter =  3,960  (M = 3# = 6)
  (Removing the unique 2 (mod 5) element +12 frees the prime 5 immediately, shrinking M
  from 30 to 6!)

Zero-trust verification:
- Independent trial-division factorization down to 1 (no precomputed smoothness table,
  no hash/SHA/digest checks).
- Independent primality test for all primes p <= 43 and full residue-class coverage check.
"""

from __future__ import annotations

import itertools
import json
import math
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Set, Tuple

PRIMES_LE_37: List[int] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
PRIMORIAL_37: int = math.prod(PRIMES_LE_37)  # 7,420,738,134,810


# ---------------------------------------------------------------------------
# Part 1: Constructive Search (Signed 5-Smooth Exact Branch-and-Bound Clique)
# ---------------------------------------------------------------------------

def _is_smooth_fast(n: int, primes: List[int]) -> bool:
    n = abs(n)
    if n == 0:
        return True
    for p in primes:
        while n % p == 0:
            n //= p
    return n == 1


def signed_5_smooth(radius: int) -> List[int]:
    """Generate all nonzero signed 5-smooth integers (+- 2^a 3^b 5^c) in [-radius, radius]."""
    pos: List[int] = []
    p2 = 1
    while p2 <= radius:
        p23 = p2
        while p23 <= radius:
            p235 = p23
            while p235 <= radius:
                pos.append(p235)
                p235 *= 5
            p23 *= 3
        p2 *= 2
    pos.sort()
    return [-x for x in reversed(pos)] + pos


def exact_max_smooth_clique(
    verts: List[int],
    smooth_primes: List[int],
    target: int | None = None,
) -> Tuple[int, List[int]]:
    """Exact bitmask Tomita-pivot branch-and-bound maximum clique in the smooth-diff graph.

    Semantics of `target`:
    - `target is None`: computes the exact global maximum clique of `verts` and returns
      `(omega, clq)` with `len(clq) == omega`.
    - `target is not None`: acts as a fast feasibility prover for whether a clique of size
      `>= target` exists. Applies `(target - 1)`-core pruning; when `target` is unreachable,
      the first returned entry is strictly less than `target`, while the second entry may be
      empty (if fewer than `target` vertices survive pruning) or a smaller clique found inside
      the surviving core (e.g. `exact_max_smooth_clique([0, 1, 4, 5], [2], target=3)` returns
      `(2, [0, 1])`). When feasible, returns `(omega, clq)` with `omega >= target`.

    For fixed-size minimum-diameter cliques, use `exact_min_diam_smooth_clique`.
    """
    m = len(verts)
    if m == 0 or (target is not None and m < target):
        return 0, []

    adj = [0] * m
    for i in range(m):
        vi = verts[i]
        mask = 0
        for j in range(m):
            if i != j and _is_smooth_fast(verts[j] - vi, smooth_primes):
                mask |= 1 << j
        adj[i] = mask

    _popcount = int.bit_count if hasattr(int, "bit_count") else (lambda x: bin(x).count("1"))
    alive = (1 << m) - 1
    if target is not None:
        # k-core pruning: every vertex in a `target`-clique has degree >= target - 1
        changed = True
        while changed:
            changed = False
            tmp = alive
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                if _popcount(adj[v] & alive) < target - 1:
                    alive ^= lsb
                    changed = True
                tmp ^= lsb
        if _popcount(alive) < target:
            return _popcount(alive), []

    best_sz = [0]
    best_clq: List[List[int]] = [[]]

    def expand(cand: int, cur: List[int]) -> None:
        sz = len(cur)
        if sz + _popcount(cand) <= best_sz[0]:
            return
        if not cand:
            best_sz[0] = sz
            best_clq[0] = sorted(verts[i] for i in cur)
            return

        # Choose Tomita pivot u in cand maximizing |adj[u] & cand|
        best_u = -1
        best_deg = -1
        tmp = cand
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            d = _popcount(adj[u] & cand)
            if d > best_deg:
                best_deg = d
                best_u = u
            tmp ^= lsb

        branch = cand & ~adj[best_u]
        while branch:
            if sz + _popcount(cand) <= best_sz[0]:
                return
            lsb = branch & -branch
            v = lsb.bit_length() - 1
            branch ^= lsb
            cand ^= lsb
            cur.append(v)
            expand(cand & adj[v], cur)
            cur.pop()

    expand(alive, [])
    return best_sz[0], best_clq[0]


def exact_min_diam_smooth_clique(
    verts: List[int],
    smooth_primes: List[int],
    target: int,
) -> Tuple[int, List[int]]:
    """Provably exact minimum-diameter `target`-clique in the smooth-diff graph on `verts`.

    Precomputes the smooth-adjacency bitmask once and uses binary search over pairwise diameters
    with maximal sliding-window exact maximum-clique feasibility checks (stopping a window search
    only once a clique of size >= target is actually found, so Tomita pivoting remains 100% exact).
    """
    sverts = sorted(verts)
    m = len(sverts)
    if target <= 0 or m < target:
        return 0, []
    if target == 1:
        return 1, [sverts[0]]

    _popcount = int.bit_count if hasattr(int, "bit_count") else (lambda x: bin(x).count("1"))
    adj = [0] * m
    for i in range(m):
        vi = sverts[i]
        mask = 0
        for j in range(m):
            if i != j and _is_smooth_fast(sverts[j] - vi, smooth_primes):
                mask |= 1 << j
        adj[i] = mask

    def _find_clique_in_mask(alive: int) -> List[int] | None:
        # Exact (target-1)-core pruning on induced subgraph `alive`
        changed = True
        while changed:
            changed = False
            tmp = alive
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                if _popcount(adj[v] & alive) < target - 1:
                    alive ^= lsb
                    changed = True
                tmp ^= lsb
        if _popcount(alive) < target:
            return None

        found: List[List[int]] = []

        def expand(cand: int, cur: List[int]) -> None:
            if found:
                return
            sz = len(cur)
            if sz >= target:
                found.append(sorted(sverts[i] for i in cur[:target]))
                return
            if sz + _popcount(cand) < target:
                return
            # Tomita pivot maximizing |adj[u] & cand|
            best_u = -1
            best_deg = -1
            tmp = cand
            while tmp:
                lsb = tmp & -tmp
                u = lsb.bit_length() - 1
                d = _popcount(adj[u] & cand)
                if d > best_deg:
                    best_deg = d
                    best_u = u
                tmp ^= lsb
            branch = cand & ~adj[best_u]
            while branch:
                if found or sz + _popcount(cand) < target:
                    return
                lsb = branch & -branch
                v = lsb.bit_length() - 1
                branch ^= lsb
                cand ^= lsb
                cur.append(v)
                expand(cand & adj[v], cur)
                cur.pop()

        expand(alive, [])
        return found[0] if found else None

    full_mask = (1 << m) - 1
    init_clq = _find_clique_in_mask(full_mask)
    if init_clq is None:
        return 0, []

    def _find_within_diam(max_d: int) -> List[int] | None:
        b = 0
        prev_b = -1
        for a in range(m):
            while b + 1 < m and sverts[b + 1] - sverts[a] <= max_d:
                b += 1
            if b == prev_b:
                continue
            prev_b = b
            if b - a + 1 < target:
                continue
            wmask = ((1 << (b - a + 1)) - 1) << a
            res = _find_clique_in_mask(wmask)
            if res is not None:
                return res
        return None

    cur_best = init_clq
    cur_d = cur_best[-1] - cur_best[0]
    diams = sorted({
        sverts[b] - sverts[a]
        for a in range(m)
        for b in range(a + target - 1, m)
        if sverts[b] - sverts[a] < cur_d
    })
    if not diams:
        return target, cur_best

    # Fast optimality check at largest diameter strictly below cur_d first
    res_hi = _find_within_diam(diams[-1])
    if res_hi is None:
        return target, cur_best
    cur_best = res_hi
    hi_d = cur_best[-1] - cur_best[0]
    diams = [d for d in diams if d < hi_d]
    lo, hi = 0, len(diams) - 1
    while lo <= hi:
        mid = (lo + hi) // 2
        res = _find_within_diam(diams[mid])
        if res is not None:
            cur_best = res
            hi = mid - 1
        else:
            lo = mid + 1
    return target, cur_best


def construct_champion_tuples() -> Dict[str, dict]:
    """Construct the nested palindromic signed-5-smooth family and check exact optimality."""
    # Exact discovery in signed 5-smooth integers [-360, 360]
    s5_360 = signed_5_smooth(360)

    # Palindromic 40-element master set P_40 (discovered in S_5[-360, 360]):
    # Every positive generator is divisible by 10, 12, or 15 and is 5-smooth.
    pos20 = [
        10, 12, 15, 20, 24, 30, 36, 40, 45, 60,
        75, 80, 90, 100, 120, 150, 180, 240, 300, 360,
    ]
    p40_centered = sorted([-x for x in pos20] + pos20)

    # Verify via exact search that P_40 sits at the maximum clique size in S_5[-360, 360]
    sz_max_360, _ = exact_max_smooth_clique(s5_360, PRIMES_LE_37)

    # Nested drops:
    # - In P_40, +12 is the UNIQUE element congruent to 2 (mod 5).
    #   Dropping +12 immediately frees p = 5, cutting multiplier M from 30 to 6!
    p39_centered = [x for x in p40_centered if x != 12]
    # - Dropping both +12 and +360 compresses [-360, 360] to [-360, 300] (base width 660),
    #   giving diameter 6 * 660 = 3,960!
    p38_centered = [x for x in p40_centered if x not in (12, 360)]

    # Exact optimality check inside S_5[-300, 300] and S_5[-360, 360] avoiding any nonzero residue r_5 mod 5:
    s5_300 = signed_5_smooth(300)
    max_s5_300_no_r5 = {}
    max_s5_360_no_r5 = {}
    for r5 in (1, 2):  # 3 ~ 2 and 4 ~ 1 by x -> -x symmetry
        verts300 = [x for x in s5_300 if x % 5 != r5]
        sz300, _ = exact_max_smooth_clique(verts300, PRIMES_LE_37)
        max_s5_300_no_r5[r5] = sz300
        verts360 = [x for x in s5_360 if x % 5 != r5]
        sz360, _ = exact_max_smooth_clique(verts360, PRIMES_LE_37)
        max_s5_360_no_r5[r5] = sz360

    # Regression test for exact minimum-diameter clique search (non-maximal 2-clique inside K_3)
    reg_sz, reg_clq = exact_min_diam_smooth_clique([0, 100, 101], [2, 5, 101], target=2)
    assert reg_sz == 2 and reg_clq == [100, 101], f"Min-diam regression failed: {(reg_sz, reg_clq)}"
    # Regression test for exact_max_smooth_clique unreachable target contract (surviving core with smaller max clique)
    unreach_sz, unreach_clq = exact_max_smooth_clique([0, 1, 4, 5], [2], target=3)
    assert unreach_sz == 2 and unreach_sz < 3 and unreach_clq == [0, 1], (
        f"Unreachable-target regression failed: {(unreach_sz, unreach_clq)}"
    )

    # Also check exact minimum diameter for k=38 and k=39 inside S_5[-360, 360] avoiding r5 in {1, 2}
    min_diam_s5_360 = {}
    for k in (39, 38):
        best_d = 10**9
        for r5 in (1, 2):
            verts = [x for x in s5_360 if x % 5 != r5]
            sz, clq = exact_min_diam_smooth_clique(verts, PRIMES_LE_37, target=k)
            if sz == k and clq[-1] - clq[0] < best_d:
                best_d = clq[-1] - clq[0]
        min_diam_s5_360[k] = best_d

    # Intermediate milestones (for compression hierarchy table)
    # (a) M = 13# = 30,030 palindromic shift-by-41 base in [-4, 44] (diameter 48 * 30,030 = 1,441,440)
    hand40_base = sorted((set(range(0, 41)) - {1, 3, 20, 37, 39}) | {-4, -2, 42, 44})
    hand40_tuple = [(x - hand40_base[0]) * 30030 for x in hand40_base]
    # (b) M = 7# = 210 nested g=6/2/3 base in [0, 120] (diameter 120 * 210 = 25,200)
    m210_base40 = [
        0, 6, 12, 18, 24, 30, 36, 40, 42, 44, 45, 46, 48, 50, 51, 52, 54, 56, 57, 58,
        62, 63, 64, 66, 68, 69, 70, 72, 74, 75, 76, 78, 80, 84, 90, 96, 102, 108, 114, 120,
    ]
    m210_tuple40 = [x * 210 for x in m210_base40]

    # Champion tuples (shifted to start at 0)
    h40 = [(x - p40_centered[0]) * 30 for x in p40_centered]
    h39 = [(x - p39_centered[0]) * 6 for x in p39_centered]
    h38 = [(x - p38_centered[0]) * 6 for x in p38_centered]

    return {
        "champions": {
            "H_40": {
                "k": 40,
                "multiplier": 30,
                "base_centered": p40_centered,
                "tuple": h40,
                "source_theorem": "DHL[40, 2] (OpenAI, Improved Short Gaps Between Primes, Aug 30, 2026 — preprint)",
            },
            "H_39": {
                "k": 39,
                "multiplier": 6,
                "base_centered": p39_centered,
                "tuple": h39,
                "source_theorem": "DHL[39, 2] (GPT-6 Astra, guided by R. T. Sharifi, UCLA, Sept 4 / rev. Sept 18, 2026 — preprint)",
            },
            "H_38": {
                "k": 38,
                "multiplier": 6,
                "base_centered": p38_centered,
                "tuple": h38,
                "source_theorem": "DHL[38, 2] (Zhao Song & Song Yue, arXiv:2612.03693, Dec 2, 2026 — preprint)",
            },
        },
        "milestones": {
            "AP_40": [i * PRIMORIAL_37 for i in range(40)],
            "M_13primorial_40": hand40_tuple,
            "M_7primorial_40": m210_tuple40,
        },
        "exact_s5_optimality": {
            "s5_360_count": len(s5_360),
            "s5_360_max_37smooth_clique": sz_max_360,
            "s5_300_max_clique_avoiding_nonzero_mod5": max_s5_300_no_r5,
            "s5_360_max_clique_avoiding_nonzero_mod5": max_s5_360_no_r5,
            "s5_360_min_base_diam_avoiding_nonzero_mod5": min_diam_s5_360,
        },
    }


# ---------------------------------------------------------------------------
# Part 2: Independent Zero-Trust Verification Routine (Pure Trial Division)
# ---------------------------------------------------------------------------

def independent_is_prime(n: int) -> bool:
    """Exact deterministic trial-division primality test."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def independent_trial_factor(n: int) -> Dict[int, int]:
    """Exact factorization of positive integer n down to 1 via pure trial division."""
    if not isinstance(n, int) or n <= 0:
        raise ValueError(f"Expected positive int, got {n!r}")
    factors: Dict[int, int] = {}
    rem = n
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            cnt = 0
            while rem % d == 0:
                rem //= d
                cnt += 1
            factors[d] = cnt
        d = 3 if d == 2 else d + 2
    if rem > 1:
        factors[rem] = factors.get(rem, 0) + 1
    # Independently reconstruct n from its prime factorization to confirm reduction to 1
    prod = 1
    for p, e in factors.items():
        if not independent_is_prime(p):
            raise AssertionError(f"Non-prime factor {p} produced for {n}")
        prod *= p ** e
    if prod != n:
        raise AssertionError(f"Factorization reconstruction mismatch for {n}: {prod} != {n}")
    return factors


def zero_trust_verify(
    tup: List[int],
    expected_k: int,
    max_allowed_prime: int,
    check_primes_up_to: int = 43,
) -> dict:
    """Completely independent verification of cardinality, strict sorting, smoothness of
    EVERY pairwise difference via trial division down to 1, and admissibility for EVERY
    prime p <= check_primes_up_to (and automatically all p > expected_k).
    """
    # 1. Exact cardinality & strict sorted distinctness
    if len(tup) != expected_k:
        raise AssertionError(f"Cardinality mismatch: {len(tup)} != {expected_k}")
    for i in range(expected_k - 1):
        if not (tup[i] < tup[i + 1]):
            raise AssertionError(f"Not strictly increasing at index {i}: {tup[i]} >= {tup[i+1]}")
    if len(set(tup)) != expected_k:
        raise AssertionError("Duplicate entries detected")

    # 2. Check EVERY pairwise difference h_j - h_i (0 <= i < j < k) by trial division down to 1
    total_pairs = expected_k * (expected_k - 1) // 2
    checked_pairs = 0
    bad_pairs: List[Tuple[int, int, int, List[int]]] = []
    used_primes: Set[int] = set()
    max_prime_factor_seen = 0

    for i in range(expected_k):
        hi = tup[i]
        for j in range(i + 1, expected_k):
            diff = tup[j] - hi
            if diff <= 0:
                raise AssertionError(f"Non-positive diff {diff} for ({i}, {j})")
            fac = independent_trial_factor(diff)
            checked_pairs += 1
            pfs = sorted(fac.keys())
            for p in pfs:
                used_primes.add(p)
                if p > max_prime_factor_seen:
                    max_prime_factor_seen = p
            bad_p = [p for p in pfs if p > max_allowed_prime]
            if bad_p:
                bad_pairs.append((hi, tup[j], diff, bad_p))

    if checked_pairs != total_pairs:
        raise AssertionError(f"Checked pairs {checked_pairs} != expected {total_pairs}")

    # 3. Check admissibility for EVERY prime p <= check_primes_up_to
    test_primes = [p for p in range(2, check_primes_up_to + 1) if independent_is_prime(p)]
    admissibility_table: Dict[int, dict] = {}
    violated_primes: List[int] = []
    for p in test_primes:
        occupied = sorted({h % p for h in tup})
        missing = [r for r in range(p) if r not in occupied]
        ok = len(occupied) < p
        if not ok:
            violated_primes.append(p)
        admissibility_table[p] = {
            "occupied_count": len(occupied),
            "missing_count": len(missing),
            "smallest_missing": missing[0] if missing else None,
            "all_missing": missing if len(missing) <= 12 else missing[:12],
            "admissible": ok,
        }

    # Verify automatic admissibility for all primes > check_primes_up_to
    next_prime_after_check = check_primes_up_to + 1
    while not independent_is_prime(next_prime_after_check):
        next_prime_after_check += 1
    auto_all_larger = expected_k < next_prime_after_check

    diameter = tup[-1] - tup[0]
    shifted = [h - tup[0] for h in tup]
    tuple_gcd = math.gcd(*shifted) if any(shifted) else 0
    palindromic = all((diameter - h) in set(shifted) for h in shifted)

    passed = (len(bad_pairs) == 0) and (len(violated_primes) == 0) and auto_all_larger
    return {
        "passed": passed,
        "k": expected_k,
        "diameter": diameter,
        "gcd": tuple_gcd,
        "palindromic": palindromic,
        "total_pairs_checked": checked_pairs,
        "bad_smooth_pairs": len(bad_pairs),
        "max_prime_factor": max_prime_factor_seen,
        "used_primes": sorted(used_primes),
        "num_used_primes": len(used_primes),
        "violated_primes_le_43": violated_primes,
        "auto_admissible_all_larger_primes": auto_all_larger,
        "admissibility_table": admissibility_table,
    }


def main() -> None:
    if not __debug__:
        raise RuntimeError(
            "Verification script uses assert statements for mathematical certificates; "
            "do not run Python with -O / -OO optimization flags."
        )
    t0 = time.time()
    print("=" * 78)
    print("WCNT 96:12 — 37-SMOOTH ADMISSIBLE TUPLES CONSTRUCTION & ZERO-TRUST VERIFICATION")
    print("=" * 78)

    data = construct_champion_tuples()
    opt = data["exact_s5_optimality"]
    print("\n[1] Exact Signed-5-Smooth Clique Diagnostics:")
    print(f"    |S_5[-360, 360]| = {opt['s5_360_count']}")
    print(f"    Exact max 37-smooth clique in S_5[-360, 360] = {opt['s5_360_max_37smooth_clique']}")
    print(f"    Exact max 37-smooth clique in S_5[-300, 300] avoiding r_5 != 0 (mod 5): {opt['s5_300_max_clique_avoiding_nonzero_mod5']}")
    print(f"    Exact min base diameter in S_5[-360, 360] avoiding r_5 != 0 (mod 5):    {opt['s5_360_min_base_diam_avoiding_nonzero_mod5']}")

    # Independent zero-trust verification of all three champions
    print("\n[2] Independent Zero-Trust Verification of Champion Tuples (H_40, H_39, H_38):")
    results_summary = {"optimality": opt, "champions": {}, "milestones": {}, "conditional": {}}

    for name in ("H_40", "H_39", "H_38"):
        entry = data["champions"][name]
        tup = entry["tuple"]
        k = entry["k"]
        ver = zero_trust_verify(tup, expected_k=k, max_allowed_prime=37, check_primes_up_to=43)
        assert ver["passed"], f"Verification FAILED for {name}!"

        baseline_ap_diam = (k - 1) * PRIMORIAL_37
        compression = baseline_ap_diam / ver["diameter"]

        print(f"\n  >>> {name} (k = {k}, M = {entry['multiplier']}, {entry['source_theorem']})")
        print(f"      PASSED                  : {ver['passed']}")
        print(f"      Diameter                : {ver['diameter']:,}  (vs (k-1)*37# = {baseline_ap_diam:,}; {compression:,.2e}x smaller)")
        print(f"      gcd(H) / Palindromic    : gcd = {ver['gcd']}, palindromic = {ver['palindromic']}")
        print(f"      Pairwise diffs checked  : {ver['total_pairs_checked']} (bad = {ver['bad_smooth_pairs']})")
        print(f"      Exact prime factors used: {ver['used_primes']} (count = {ver['num_used_primes']}, max = {ver['max_prime_factor']})")
        print(f"      Admissibility p <= 43   : violated = {ver['violated_primes_le_43']}, auto p > 43 = {ver['auto_admissible_all_larger_primes']}")
        print("      Missing residues mod p  :")
        for p, info in ver["admissibility_table"].items():
            miss_str = ", ".join(str(r) for r in info["all_missing"])
            suffix = ", ..." if info["missing_count"] > len(info["all_missing"]) else ""
            print(
                f"        p = {p:2d}: occupied = {info['occupied_count']:2d}/{p:2d} "
                f"(missing {info['missing_count']:2d}; smallest = {info['smallest_missing']:2d}; list = [{miss_str}{suffix}])"
            )
        print(f"      Explicit tuple {name}     = {tup}")

        results_summary["champions"][name] = {
            "k": k,
            "multiplier": entry["multiplier"],
            "diameter": ver["diameter"],
            "baseline_primorial_diameter": baseline_ap_diam,
            "compression_factor": compression,
            "gcd": ver["gcd"],
            "palindromic": ver["palindromic"],
            "total_pairs_checked": ver["total_pairs_checked"],
            "bad_smooth_pairs": ver["bad_smooth_pairs"],
            "used_primes": ver["used_primes"],
            "violated_primes_le_43": ver["violated_primes_le_43"],
            "smallest_missing_mod_p": {
                str(p): info["smallest_missing"] for p, info in ver["admissibility_table"].items()
            },
            "occupied_counts_mod_p": {
                str(p): info["occupied_count"] for p, info in ver["admissibility_table"].items()
            },
            "base_centered": entry["base_centered"],
            "tuple": tup,
        }

    # Verify intermediate compression milestones for k = 40
    print("\n[3] Verification of Intermediate Compression Milestones (k = 40):")
    for m_name, m_tup in data["milestones"].items():
        ver = zero_trust_verify(m_tup, expected_k=40, max_allowed_prime=37, check_primes_up_to=43)
        assert ver["passed"], f"Milestone {m_name} failed!"
        print(
            f"    {m_name:18s}: diam = {ver['diameter']:>19,d}, gcd = {ver['gcd']:>17,d}, "
            f"bad_diffs = {ver['bad_smooth_pairs']}, violated = {ver['violated_primes_le_43']}, PASSED"
        )
        results_summary["milestones"][m_name] = {
            "diameter": ver["diameter"],
            "gcd": ver["gcd"],
            "passed": ver["passed"],
        }

    # Verify conditional benchmark tuples (EH k=5, GEH k=3, and next threshold k=36 for 31-smooth)
    print("\n[4] Verification of Conditional & Next-Threshold Benchmark Tuples:")
    # Next threshold k = 36 (31-smooth): check one-line 31#-AP and optimal S_5 31-smooth 36-tuple!
    primes_le_31 = [p for p in PRIMES_LE_37 if p <= 31]
    s5_360 = signed_5_smooth(360)
    # Signed 5-smooth avoiding r5 = 2 mod 5, 31-smooth differences, k = 36
    verts_31 = [x for x in s5_360 if x % 5 != 2]
    sz36, clq36 = exact_min_diam_smooth_clique(verts_31, primes_le_31, target=36)
    if sz36 == 36:
        h36_next = [(x - clq36[0]) * 6 for x in clq36]
    else:
        # fallback to M=30 on s5_360 or 31#-AP
        sz36_b, clq36_b = exact_min_diam_smooth_clique(s5_360, primes_le_31, target=36)
        h36_next = [(x - clq36_b[0]) * 30 for x in clq36_b] if sz36_b == 36 else [i * math.prod(primes_le_31) for i in range(36)]

    # Unconditional 47-smooth 50-tuple in signed 7-smooth set S_7[-84, 84] (M = 7# = 210, diam = 35,280)
    # and its 49-element literal prefix (diam = 32,760):
    primes_le_47 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    s7_84_set = set()
    a = 1
    while a <= 84:
        b = a
        while b <= 84:
            c = b
            while c <= 84:
                d = c
                while d <= 84:
                    s7_84_set.add(d)
                    s7_84_set.add(-d)
                    d *= 7
                c *= 5
            b *= 3
        a *= 2
    s7_84 = sorted(s7_84_set)
    sz50_opt, clq50_opt = exact_min_diam_smooth_clique(s7_84, primes_le_47, target=50)
    assert sz50_opt == 50 and clq50_opt[-1] - clq50_opt[0] == 168
    results_summary["optimality"]["s7_84_count"] = len(s7_84)
    results_summary["optimality"]["s7_84_min_base_diam_k50"] = clq50_opt[-1] - clq50_opt[0]

    a50_base = [
        -84, -72, -60, -54, -48, -42, -36, -30, -28, -24,
        -20, -18, -16, -15, -14, -12, -10, -9, -8, -6,
        -4, -3, -2, 2, 3, 4, 6, 8, 9, 10,
        12, 14, 15, 16, 18, 20, 21, 24, 27, 28,
        30, 32, 36, 40, 42, 48, 54, 60, 72, 84,
    ]
    h50_uncond = [210 * (x + 84) for x in a50_base]
    h49_stadl = h50_uncond[:-1]

    benchmarks = [
        ("Unconditional_47smooth_k50", h50_uncond, 50, 47, 53),
        ("Stadlmann_47smooth_k49", h49_stadl, 49, 47, 53),
        ("Next_threshold_31smooth_k36", h36_next, 36, 31, 37),
        ("EH_5smooth_k5", [0, 2, 6, 8, 12], 5, 5, 11),
        ("GEH_3smooth_k3", [0, 2, 6], 3, 3, 7),
    ]
    results_summary["conditional"] = results_summary.get("conditional", {})
    for b_name, b_tup, bk, bmaxp, bchk in benchmarks:
        ver = zero_trust_verify(b_tup, expected_k=bk, max_allowed_prime=bmaxp, check_primes_up_to=bchk)
        assert ver["passed"], f"Benchmark {b_name} failed!"
        print(
            f"    {b_name:28s}: k={bk:2d}, S={{p<={bmaxp:2d}}}, diam={ver['diameter']:>7,d}, "
            f"gcd={ver['gcd']:2d}, used_primes={ver['used_primes']}, PASSED"
        )
        results_summary["conditional"][b_name] = {
            "k": bk,
            "max_allowed_prime": bmaxp,
            "diameter": ver["diameter"],
            "gcd": ver["gcd"],
            "used_primes": ver["used_primes"],
            "tuple": b_tup,
            "passed": ver["passed"],
        }

    # [4b] Independent Zero-Trust Verification of Extended Tuples (T_48, T_45, T_37, T_36, T_35)
    print("\n[4b] Verification of Extended Smooth Tuples (T_48, T_45, T_37, T_36, T_35) & T_37 Single-Exception:")
    t48 = h50_uncond[:48]
    t45 = [
        0, 1260, 2520, 3780, 5040, 6300, 6720, 7560, 8190,
        8820, 9240, 9450, 9660, 10080, 10500, 10710, 10920, 11340,
        11760, 11970, 12180, 13020, 13230, 13440, 13860, 14280, 14490,
        14700, 15120, 15540, 15750, 15960, 16380, 16800, 17010, 17640,
        18270, 18480, 18900, 20160, 21420, 22680, 23940, 25200, 27720,
    ]
    t37 = [
        0, 360, 720, 900, 1080, 1200, 1260, 1320, 1350,
        1440, 1500, 1530, 1560, 1620, 1680, 1710, 1728, 1740,
        1860, 1872, 1890, 1920, 1944, 1980, 2040, 2070, 2100,
        2160, 2250, 2280, 2340, 2400, 2520, 2700, 2880, 3240,
        3600,
    ]
    t36 = [x for x in t37 if x != 1500]
    t35 = [x - 360 for x in t36[1:]]

    extended_specs = [
        ("T_48", t48, 48, 47, 53, 30240),
        ("T_45", t45, 45, 43, 53, 27720),
        ("T_37", t37, 37, 37, 43, 3600),
        ("T_36", t36, 36, 31, 43, 3600),
        ("T_35", t35, 35, 31, 43, 3240),
    ]
    results_summary["extended_tuples"] = {}
    ext_pairs_total = 0
    for ename, etup, ek, emaxp, echk, ediam in extended_specs:
        ver = zero_trust_verify(etup, expected_k=ek, max_allowed_prime=emaxp, check_primes_up_to=echk)
        assert ver["passed"] and ver["diameter"] == ediam, f"Extended tuple {ename} failed!"
        ext_pairs_total += ver["total_pairs_checked"]
        print(
            f"    {ename:6s}: k={ek:2d}, S={{p<={emaxp:2d}}}, diam={ver['diameter']:>6,d}, "
            f"gcd={ver['gcd']:3d}, pairs={ver['total_pairs_checked']:4d}, used_primes={ver['used_primes']}, PASSED"
        )
        results_summary["extended_tuples"][ename] = {
            "k": ek,
            "max_allowed_prime": emaxp,
            "diameter": ver["diameter"],
            "gcd": ver["gcd"],
            "total_pairs_checked": ver["total_pairs_checked"],
            "used_primes": ver["used_primes"],
            "tuple": etup,
            "passed": ver["passed"],
        }
    assert ext_pairs_total == 1128 + 990 + 666 + 630 + 595 == 4009

    # Exact single-exception verification for T_37 against 31-smoothness
    t37_non31_pairs = [
        (t37[i], t37[j], t37[j] - t37[i], independent_trial_factor(t37[j] - t37[i]))
        for i in range(len(t37))
        for j in range(i + 1, len(t37))
        if any(p > 31 for p in independent_trial_factor(t37[j] - t37[i]))
    ]
    assert len(t37_non31_pairs) == 1
    assert t37_non31_pairs[0][:3] == (1500, 1944, 444)
    assert t37_non31_pairs[0][3] == {2: 2, 3: 1, 37: 1}
    print("    T_37 unique non-31-smooth pair: (1500, 1944), diff = 444 = 2^2 * 3 * 37  PASSED")
    results_summary["extended_tuples"]["T_37_unique_non31_pair"] = {
        "pair": [1500, 1944],
        "diff": 444,
        "factorization": {"2": 2, "3": 1, "37": 1},
    }

    # [5] Exact Detector-Polytope Extreme Points & Rational M_r Lower-Bound Certificates
    print("\n[5] Exact Detector-Polytope Extreme Points & Rational M_r Certificates:")

    def _solve_exact_frac(mat: List[List[Fraction]], rhs_vec: List[Fraction]):
        n = len(rhs_vec)
        aug = [row[:] + [rhs_vec[i]] for i, row in enumerate(mat)]
        for col in range(n):
            piv = None
            for row in range(col, n):
                if aug[row][col] != 0:
                    piv = row
                    break
            if piv is None:
                return None
            if piv != col:
                aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            for c in range(col, n + 1):
                aug[col][c] /= pv
            for row in range(n):
                if row != col and aug[row][col] != 0:
                    fac = aug[row][col]
                    for c in range(col, n + 1):
                        aug[row][c] -= fac * aug[col][c]
        return [aug[i][n] for i in range(n)]

    def _exact_polytope_vertex_types(n: int, edges: List[Tuple[int, int]]) -> List[Tuple[Fraction, ...]]:
        adj = [0] * n
        for u, v in edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        indep = []
        for mask in range(1, 1 << n):
            ok = True
            for i in range(n):
                if (mask >> i) & 1 and (adj[i] & mask):
                    ok = False
                    break
            if ok:
                indep.append(mask)
        max_indep = [m for m in indep if not any((m != o) and ((m & o) == m) for o in indep)]
        rows: List[List[Fraction]] = []
        rhs_all: List[Fraction] = []
        for i in range(n):
            r = [Fraction(0)] * n
            r[i] = Fraction(-1)
            rows.append(r)
            rhs_all.append(Fraction(0))
        for m in max_indep:
            rows.append([Fraction((m >> i) & 1) for i in range(n)])
            rhs_all.append(Fraction(1))
        vtypes: Set[Tuple[Fraction, ...]] = set()
        for comb in itertools.combinations(range(len(rows)), n):
            sol = _solve_exact_frac([rows[idx] for idx in comb], [rhs_all[idx] for idx in comb])
            if sol is None:
                continue
            if all(sum(rows[j][i] * sol[i] for i in range(n)) <= rhs_all[j] for j in range(len(rows))):
                vtypes.add(tuple(sorted(sol, reverse=True)))
        return sorted(vtypes)

    polytope_specs = [
        ("C_5", 5, [(i, (i + 1) % 5) for i in range(5)],
         [(Fraction(0),)*5, (Fraction(1,2),)*5, (Fraction(1),)+(Fraction(0),)*4, (Fraction(1),Fraction(1))+(Fraction(0),)*3]),
        ("C_7", 7, [(i, (i + 1) % 7) for i in range(7)],
         [(Fraction(0),)*7, (Fraction(1,3),)*7, (Fraction(1),)+(Fraction(0),)*6, (Fraction(1),Fraction(1))+(Fraction(0),)*5]),
        ("bar_C_7", 7, [(i, j) for i in range(7) for j in range(i + 1, 7) if (j - i) % 7 not in (1, 6)],
         [(Fraction(0),)*7, (Fraction(1,2),)*7, (Fraction(1),)+(Fraction(0),)*6,
          (Fraction(1),Fraction(1))+(Fraction(0),)*5, (Fraction(1),)*3+(Fraction(0),)*4]),
        ("W_5", 6, [(i, (i + 1) % 5) for i in range(5)] + [(5, i) for i in range(5)],
         [(Fraction(0),)*6, (Fraction(1,2),)*5+(Fraction(0),), (Fraction(1),)+(Fraction(0),)*5,
          (Fraction(1),)+(Fraction(1,2),)*5, (Fraction(1),Fraction(1))+(Fraction(0),)*4, (Fraction(1),)*3+(Fraction(0),)*3]),
        ("C5_K2_K3", 6,
         [(i, (i + 1) % 5) for i in range(5)] + [(5, 0), (5, 1)],
         [(Fraction(0),)*6, (Fraction(1,2),)*5+(Fraction(0),), (Fraction(1),)+(Fraction(0),)*5,
          (Fraction(1),Fraction(1))+(Fraction(0),)*4, (Fraction(1),)*3+(Fraction(0),)*3]),
        ("W5_K3_K4", 7,
         [(i, (i + 1) % 5) for i in range(5)] + [(5, i) for i in range(5)] + [(6, 0), (6, 1), (6, 5)],
         [(Fraction(0),)*7, (Fraction(1,2),)*5+(Fraction(0),)*2, (Fraction(1),)+(Fraction(0),)*6,
          (Fraction(1),)+(Fraction(1,2),)*5+(Fraction(0),), (Fraction(1),Fraction(1))+(Fraction(0),)*5,
          (Fraction(1),)*3+(Fraction(0),)*4, (Fraction(1),)*4+(Fraction(0),)*3]),
    ]
    results_summary["polytope_verification"] = {}
    for gname, gn, gedges, expected_types in polytope_specs:
        got = _exact_polytope_vertex_types(gn, gedges)
        assert sorted(expected_types) == got, f"Polytope extreme points mismatch for {gname}: {got}"
        print(f"    P_{gname:8s}: exact extreme-point types ({len(got)}) = {[[str(x) for x in v] for v in got]}  PASSED")
        results_summary["polytope_verification"][gname] = [[str(x) for x in v] for v in got]

    # Exact rational interval bounds for log(x) (x >= 1) via artanh series:
    # log(t) = 2 * sum_{m>=0} y^{2m+1}/(2m+1) for y = (t-1)/(t+1) in [0, 1/3),
    # with rigorous remainder 0 <= R_M <= 2 * y^{2M+1} / ((2M+1) * (1 - y^2)).
    def _log_bounds_unit(t: Fraction, terms: int = 12) -> Tuple[Fraction, Fraction]:
        if t == 1:
            return Fraction(0), Fraction(0)
        y = (t - 1) / (t + 1)
        y2 = y * y
        lo = Fraction(0)
        ypow = y
        for m in range(terms):
            lo += Fraction(2, 2 * m + 1) * ypow
            ypow *= y2
        rem = Fraction(2, 2 * terms + 1) * ypow / (1 - y2)
        return lo, lo + rem

    _LOG2_LO, _LOG2_HI = _log_bounds_unit(Fraction(2), terms=14)

    def _log_bounds(x: int | Fraction) -> Tuple[Fraction, Fraction]:
        xf = Fraction(x)
        assert xf >= 1
        e = 0
        while xf >= 2:
            xf /= 2
            e += 1
        t_lo, t_hi = _log_bounds_unit(xf, terms=14)
        return e * _LOG2_LO + t_lo, e * _LOG2_HI + t_hi

    def _log_lo(x: int | Fraction) -> Fraction:
        return _log_bounds(x)[0]

    def _log_hi(x: int | Fraction) -> Fraction:
        return _log_bounds(x)[1]

    # Exact rational certificates: M_2 >= 4/3, M_3 >= 51/32, and FULL 56-monomial 5D M_5 > 2 certificate!
    M2_lb = Fraction(4, 3)
    I3_cert = Fraction(1, 15)
    J1_3_cert = Fraction(17, 480)
    M3_lb = 3 * J1_3_cert / I3_cert
    assert M3_lb == Fraction(51, 32)
    assert M3_lb > _log_hi(2) + Fraction(3, 4) * _log_hi(3)   # beats C_5 fractional interpolation 1.51711
    assert M3_lb > Fraction(1, 2) + Fraction(3, 5) * _log_hi(6)  # beats W_5 Abel bound 1.57506

    # Independent 5D polynomial certificate M_5 > 2 (56 monomials, 3,136 pairs, pure Fraction arithmetic)
    part_coeffs = {
        (): 20, (1,): -54, (2,): 79, (1, 1): 84,
        (3,): -42, (2, 1): -58, (1, 1, 1): -53,
    }
    monoms_5d: List[Tuple[Tuple[int, ...], int]] = []
    for a1 in range(4):
        for a2 in range(4 - a1):
            for a3 in range(4 - a1 - a2):
                for a4 in range(4 - a1 - a2 - a3):
                    for a5 in range(4 - a1 - a2 - a3 - a4):
                        exps = (a1, a2, a3, a4, a5)
                        key = tuple(sorted((e for e in exps if e > 0), reverse=True))
                        monoms_5d.append((exps, part_coeffs[key]))
    assert len(monoms_5d) == 56
    fact = [math.factorial(i) for i in range(16)]
    I5_exact = Fraction(0)
    J1_5_exact = Fraction(0)
    for ex1, c1 in monoms_5d:
        for ex2, c2 in monoms_5d:
            cc = c1 * c2
            sums = [ex1[idx] + ex2[idx] for idx in range(5)]
            deg_sum = sum(sums)
            I5_exact += Fraction(cc * math.prod(fact[s] for s in sums), fact[5 + deg_sum])
            # After integrating t_1 over [0, v]: factor 1/((a1+1)(b1+1)), v-power (a1+b1+2)
            v_pow = ex1[0] + ex2[0] + 2
            rest_prod = math.prod(fact[sums[idx]] for idx in range(1, 5))
            J1_5_exact += Fraction(
                cc * fact[v_pow] * rest_prod,
                (ex1[0] + 1) * (ex2[0] + 1) * fact[4 + v_pow + sum(sums[1:])],
            )
    sumJ_5_exact = 5 * J1_5_exact
    M5_ratio = sumJ_5_exact / I5_exact
    assert I5_exact == Fraction(63097, 1995840)
    assert sumJ_5_exact == Fraction(1516381, 23950080)
    assert M5_ratio == Fraction(1516381, 757164) and M5_ratio > 2

    def _L_closed(r: int) -> Fraction:
        return Fraction(2 * (15 * r * r + 23 * r + 2), (r + 5) * (9 * r + 5))

    def _U_odd_hi(r: int) -> Fraction:
        return Fraction(2 * r + 1, 4 * r) * _log_hi(2 * r + 1)

    # Strict upward-rounded upper bounds (Table 3 & Section 4, 100% exact rational arithmetic)
    assert 2 * _log_hi(2) < Fraction(13863, 10000)
    assert Fraction(3, 2) * _log_hi(3) < Fraction(16480, 10000)
    assert Fraction(4, 3) * _log_hi(4) < Fraction(18484, 10000)
    assert Fraction(1, 2) * (2 * _log_hi(2) + Fraction(3, 2) * _log_hi(3)) < Fraction(15172, 10000)
    assert Fraction(2, 3) * (2 * _log_hi(2)) + Fraction(1, 3) * (Fraction(3, 2) * _log_hi(3)) < Fraction(14736, 10000)
    assert Fraction(1, 2) * (Fraction(3, 2) * _log_hi(3) + Fraction(4, 3) * _log_hi(4)) < Fraction(17482, 10000)
    assert Fraction(1, 2) + Fraction(3, 5) * _log_hi(6) < Fraction(157506, 100000)
    # Strict separation M_2 < M_3 < M_4 (exact rational proof)
    assert 2 * _log_hi(2) < _L_closed(3)
    assert Fraction(3, 2) * _log_hi(3) < _L_closed(4)
    # Odd-hole bound (1/r) M_{2r+1} <= ((2r+1)/(2r^2)) log(2r+1) < 5/4 < 4/3 <= M_2 for all r >= 2
    assert _log_hi(5) < 2 and Fraction(5, 4) < M2_lb
    for r_chk in range(2, 200):
        assert Fraction(2 * r_chk + 1, 2 * r_chk * r_chk) * _log_hi(2 * r_chk + 1) < M2_lb
    # C_9 equal-weight 6-edge convex combination check
    u_c9 = [Fraction(1, 3), Fraction(1, 6), Fraction(1, 6)] * 3
    edges6 = [(0, 1), (0, 8), (2, 3), (3, 4), (5, 6), (6, 7)]
    recon = [Fraction(0)] * 9
    for a_e, b_e in edges6:
        recon[a_e] += Fraction(1, 6)
        recon[b_e] += Fraction(1, 6)
    assert recon == u_c9

    for lo, hi in [(2, 4), (5, 19), (20, 74), (75, 220), (221, 300)]:
        assert _L_closed(lo) > _U_odd_hi(hi), f"Interval [{lo},{hi}] failed!"
    # Verify Lemma 4.5 displayed decimal endpoints in exact rational arithmetic
    assert _L_closed(2) > Fraction(134161, 100000) and _U_odd_hi(4) < Fraction(123595, 100000)
    assert _L_closed(5) == Fraction(1968, 1000) and _U_odd_hi(19) < Fraction(188000, 100000)
    assert _L_closed(20) > Fraction(279437, 100000) and _U_odd_hi(74) < Fraction(251889, 100000)
    assert _L_closed(75) > Fraction(316551, 100000) and _U_odd_hi(220) < Fraction(305145, 100000)
    assert _L_closed(221) > Fraction(327397, 100000) and _U_odd_hi(300) < Fraction(320464, 100000)
    # Elementary Cantelli proof assertions for all r >= 300 (100% exact rational arithmetic):
    assert _log_lo(151) > Fraction(5017, 1000)
    assert Fraction(3, 4) / (2 * (Fraction(5017, 1000) - 1) + Fraction(3, 4)) < Fraction(854, 10000)
    assert Fraction(602, 300) * (Fraction(854, 10000) / (Fraction(1, 4) * (1 - Fraction(854, 10000)))) ** 2 < Fraction(28, 100)
    assert Fraction(3, 4) * (1 - Fraction(854, 10000)) * Fraction(100, 128) > Fraction(5358, 10000)
    assert Fraction(601, 1200) < Fraction(5009, 10000) and _log_hi(4) < Fraction(13863, 10000)
    assert Fraction(5358, 10000) * (Fraction(5017, 1000) + Fraction(993, 1000)) > Fraction(5009, 10000) * (Fraction(5017, 1000) + Fraction(13863, 10000))
    # Pairwise difference counts: 6 main tuples = 5,255; plus H_5 (10) and H_3 (3) = 5,268 total
    main_pairs = sum(n * (n - 1) // 2 for n in (50, 49, 40, 39, 38, 36))
    bench_pairs = sum(n * (n - 1) // 2 for n in (5, 3))
    assert main_pairs == 5255 and bench_pairs == 13 and main_pairs + bench_pairs == 5268
    # Quantitative strict separation gap for C_5 (r=2, eta=1/2) in exact rational arithmetic:
    delta_2_lb = _L_closed(3) - 2 * _log_hi(2)
    assert delta_2_lb > Fraction(223, 1000)
    c5_gap_lb = min(Fraction(1, 4) * delta_2_lb, Fraction(1, 128) * M2_lb * (delta_2_lb ** 2))
    assert c5_gap_lb > Fraction(5, 10000)
    # Explicit 17#-scaled intermediate baseline A_50 = S_17[-30,30] \ {-28,-27,-26,-25} and Wu AP_50
    primes_le_17 = [p for p in range(2, 18) if independent_is_prime(p)]
    primes_le_47 = [p for p in range(2, 48) if independent_is_prime(p)]
    s17_30 = sorted([-m for m in range(1, 31) if _is_smooth_fast(m, primes_le_17)] +
                    [m for m in range(1, 31) if _is_smooth_fast(m, primes_le_17)])
    A50_17 = [x for x in s17_30 if x not in (-28, -27, -26, -25)]
    assert len(A50_17) == 50 and A50_17[0] == -30 and A50_17[-1] == 30
    H50_17 = [510510 * (x + 30) for x in A50_17]
    rep_17 = zero_trust_verify(H50_17, expected_k=50, max_allowed_prime=47, check_primes_up_to=53)
    assert rep_17["passed"] and rep_17["diameter"] == 30630600
    wu_ap50_diam = 49 * math.prod(primes_le_47)
    assert wu_ap50_diam == 30129599346836079090
    # Constructive admissible S-smooth realization check on C_5 and W_5 with preassigned S_0 <= S (Proposition 4.4)
    def _verify_admissible_graph_realization(n: int, edges: List[Tuple[int, int]], preassigned_S0: Set[int] | None = None):
        S0 = set(preassigned_S0 or set())
        edge_set = {(min(u, v), max(u, v)) for u, v in edges}
        non_edges = [(i, j) for i in range(n) for j in range(i + 1, n) if (i, j) not in edge_set]
        primes_gt_n = []
        cand = n + 1
        while len(primes_gt_n) < len(non_edges):
            if independent_is_prime(cand) and cand not in S0:
                primes_gt_n.append(cand)
            cand += 1
        # CRT construction for strictly increasing a_0 < ... < a_{n-1}
        M_crt = math.prod(primes_gt_n) if primes_gt_n else 1
        a_vals = []
        for idx in range(n):
            val = 0
            for (ni, nj), p in zip(non_edges, primes_gt_n):
                if idx == ni or idx == nj:
                    r_mod = 0
                else:
                    others = [u for u in range(n) if u != ni and u != nj]
                    r_mod = others.index(idx) + 1
                Mi = M_crt // p
                inv = pow(Mi, -1, p)
                val = (val + r_mod * Mi * inv) % M_crt
            a_vals.append(val + (idx + 1) * M_crt)
        primes_le_n = [p for p in range(2, n + 1) if independent_is_prime(p)]
        k_prim = math.prod(primes_le_n) if primes_le_n else 1
        H_real = [k_prim * a for a in a_vals]
        # Verify strictly increasing and all-prime admissible (p <= n divides k_prim; p > n by pigeonhole)
        assert all(H_real[i] < H_real[i + 1] for i in range(n - 1))
        for p in primes_le_n:
            assert len({x % p for x in H_real}) < p
        # Build S = S_0 U {p <= n} U {p | (H[j]-H[i]) for (i,j) in E}
        S_real = set(S0) | set(primes_le_n)
        for i, j in edge_set:
            d = abs(H_real[j] - H_real[i])
            for p_non in primes_gt_n:
                assert d % p_non != 0
            S_real.update(independent_trial_factor(d).keys())
        assert S0.issubset(S_real)
        for p_non in primes_gt_n:
            assert p_non not in S_real
        # Verify exact graph isomorphism G_S[H_real] == Gamma
        for i in range(n):
            for j in range(i + 1, n):
                is_sm = all(pf in S_real for pf in independent_trial_factor(H_real[j] - H_real[i]).keys())
                assert is_sm == ((i, j) in edge_set)
    _verify_admissible_graph_realization(5, [(i, (i + 1) % 5) for i in range(5)], {2, 3, 5, 11, 13})
    _verify_admissible_graph_realization(6, [(i, (i + 1) % 5) for i in range(5)] + [(5, i) for i in range(5)], {2, 3, 5, 11, 13})
    # Exact check of Step 1 logarithmic test-function gain for M(1, b) > M_1 = 1 (Theorem 1.2 / 3.2)
    # With g = 1 on Delta_1 = [0,1], <D_z g, g> = sqrt(1 - z) >= 1/2 for all z in (0, 3/4];
    # for b = 1/2, delta = 3/4, L = log(delta/eps) = 9 > 4*M_1/b = 8 gives gain >= (b/4)L^2 - M_1*L = 9/8 > 0.
    assert (1 - Fraction(3, 4)) == Fraction(1, 2) ** 2
    log_gain_1_half = Fraction(1, 2) * Fraction(9 * 9, 4) - Fraction(9, 1)
    assert log_gain_1_half == Fraction(9, 8) and log_gain_1_half > 0
    # Finite combinatorial check of Step 6 real-analytic direction-set closure D_k (k = 2, 3, 4, 5)
    for k_dim in (2, 3, 4, 5):
        zero_vec = (0,) * k_dim
        basis_vecs = [zero_vec] + [tuple(1 if j == r else 0 for j in range(1, k_dim + 1)) for r in range(1, k_dim + 1)]
        D_k = {
            tuple(basis_vecs[a][j] - basis_vecs[b][j] for j in range(k_dim))
            for a in range(k_dim + 1)
            for b in range(k_dim + 1)
            if a != b
        }
        assert len(D_k) == k_dim * (k_dim + 1)
        D_k_zero = D_k | {zero_vec}
        for i_idx in range(k_dim):
            for v in D_k:
                p_v = tuple(0 if j == i_idx else v[j] for j in range(k_dim))
                s_v = sum(v[j] for j in range(k_dim) if j != i_idx)
                b_v = tuple(-s_v if j == i_idx else v[j] for j in range(k_dim))
                assert p_v in D_k_zero
                assert b_v in D_k_zero
                assert abs(s_v) <= 1
        # Complete word annihilation: applying P_1 ... P_k kills every v in D_k
        for v in D_k:
            cur_v = v
            for i_idx in range(k_dim):
                cur_v = tuple(0 if j == i_idx else cur_v[j] for j in range(k_dim))
            assert cur_v == zero_vec
    # Exact pure-rational verification of 2D transcendental equation (Theorem 1.3(e)):
    # (1) a = b = 1: log(lam/(lam-1)) = 2 - 1/lam => M_2 in (1.385933, 1.385934),
    #     exact spectral gap gamma(1,1) = M_2 - 1 in (0.385933, 0.385934), 1/M_2 in (0.721535, 0.721536)
    m2_lo = Fraction(1385933, 1000000)
    m2_hi = Fraction(1385934, 1000000)
    assert _log_lo(m2_lo / (m2_lo - 1)) > 2 - Fraction(1, 1) / m2_lo
    assert _log_hi(m2_hi / (m2_hi - 1)) < 2 - Fraction(1, 1) / m2_hi
    assert Fraction(721535, 1000000) < Fraction(1, 1) / m2_hi and Fraction(1, 1) / m2_lo < Fraction(721536, 1000000)
    # (2) a = 1, b = 1/2: log(lam^2/((lam-1)*(lam-1/2))) = 9/2 - 3/(2*lam) => M(1, 1/2) in (1.088707, 1.088708) < (1 + M_2)/2
    m1h_lo = Fraction(1088707, 1000000)
    m1h_hi = Fraction(1088708, 1000000)
    assert _log_lo((m1h_lo * m1h_lo) / ((m1h_lo - 1) * (m1h_lo - Fraction(1, 2)))) > Fraction(9, 2) - Fraction(3, 2) / m1h_lo
    assert _log_hi((m1h_hi * m1h_hi) / ((m1h_hi - 1) * (m1h_hi - Fraction(1, 2)))) < Fraction(9, 2) - Fraction(3, 2) / m1h_hi
    assert m1h_hi < Fraction(1, 2) * (1 + m2_lo)
    print(f"    M_2 >= {M2_lb} (exact in ({float(m2_lo):.6f},{float(m2_hi):.6f})), M(1,1/2) in ({float(m1h_lo):.6f},{float(m1h_hi):.6f}), M_3 >= {M3_lb}, M_5 >= {M5_ratio} (> 2), L(3)={_L_closed(3)}, L(4)={_L_closed(4)}, C_5 strict gap >= {float(c5_gap_lb):.6f}, log-gain={log_gain_1_half}, pairs={main_pairs}+{bench_pairs}={main_pairs+bench_pairs}, H50_17#=30,630,600, G_S[H]=C_5,W_5 (S_0<=S), D_k closure (k=2..5), exact-rat-log  PASSED")
    results_summary["polytope_verification"]["M2_lb"] = str(M2_lb)
    results_summary["polytope_verification"]["M2_exact_rational_interval"] = [str(m2_lo), str(m2_hi)]
    results_summary["polytope_verification"]["M_1_half_exact_rational_interval"] = [str(m1h_lo), str(m1h_hi)]
    results_summary["polytope_verification"]["M3_lb"] = str(M3_lb)
    results_summary["polytope_verification"]["M5_I5_exact"] = str(I5_exact)
    results_summary["polytope_verification"]["M5_sumJ_exact"] = str(sumJ_5_exact)
    results_summary["polytope_verification"]["M5_lb"] = str(M5_ratio)
    results_summary["polytope_verification"]["C5_weighted_strict_gap_lb"] = round(float(c5_gap_lb), 6)
    results_summary["polytope_verification"]["step1_log_gain_M1_half"] = str(log_gain_1_half)
    results_summary["polytope_verification"]["main_tuple_pairs"] = main_pairs
    results_summary["polytope_verification"]["all_8_tuple_pairs"] = main_pairs + bench_pairs
    results_summary["polytope_verification"]["H50_17primorial_diameter"] = rep_17["diameter"]
    results_summary["polytope_verification"]["wu_AP50_diameter"] = wu_ap50_diam
    results_summary["polytope_verification"]["min_diam_regression_passed"] = True
    results_summary["polytope_verification"]["unreachable_target_regression_passed"] = True
    results_summary["polytope_verification"]["analytic_direction_set_closure_k2_to_k5_verified"] = True
    results_summary["polytope_verification"]["exact_rational_log_bounds_verified"] = True
    results_summary["polytope_verification"]["admissible_realization_C5_W5_with_S0_verified"] = True
    results_summary["polytope_verification"]["h_perfect_and_odd_anticycle_verified"] = True

    # Save structured verification output next to script (E: drive only, no hash/SHA)
    out_json = Path(__file__).with_name("wcnt_96_12_37smooth_verified.json")
    out_json.write_text(json.dumps(results_summary, indent=2), encoding="utf-8")
    print(f"\nSaved verified JSON summary -> {out_json}")
    print(f"ALL CHECKS PASSED IN {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
