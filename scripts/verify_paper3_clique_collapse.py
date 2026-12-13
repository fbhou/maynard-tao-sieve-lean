#!/usr/bin/env python3
"""
Independent exact integer/rational verification of Paper III certificates:
  A. Three rational Krylov lower bounds: M_20 > 3.120, M_32 > 3.504, M_36 > 3.593
  B. Clique collapse through omega <= 36 (33 caps + 560 (w, s) pairs)
  C. Residual clique bounds for 4 <= s <= 9999, w >= 37 (9,996 exact checks)
  D. Spectral gap upper/lower bounds in dims 4-5 (rank-one) and 5-10 (Bernstein + Krylov)
  E. Elementary clique-collapse omega = 4 rational trial (F = 1 + 2(1 - sum x_i))

Pure Python standard library (fractions.Fraction, math.comb, math.factorial, math.isqrt).
ZERO floating-point operations in any inequality check.
"""
if not __debug__:
    raise RuntimeError("Run without -O so all assert checks remain active.")

import time
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, isqrt


# ---------------------------------------------------------------------------
# Helper: divided-monomial moments m_d = n! <1, A_n^d 1>
# ---------------------------------------------------------------------------
def divided_monomial_moments(n: int, max_d: int) -> list[Q]:
    C: dict[tuple[int, tuple[int, ...]], int] = {(0, ()): 1}
    m: list[Q] = [Q(1)]
    fact_n = factorial(n)
    for d in range(1, max_d + 1):
        D: dict[tuple[int, tuple[int, ...]], int] = {}
        for (a, J), coeff in C.items():
            # Multiplicities in J padded with zeros to length n
            zeros = n - len(J)
            # Count distinct entries
            counts: dict[int, int] = {}
            if zeros > 0:
                counts[0] = zeros
            for x in J:
                counts[x] = counts.get(x, 0) + 1
            for b, mult in counts.items():
                if b > 0:
                    idx = J.index(b)
                    K = J[:idx] + J[idx + 1 :]
                else:
                    K = J
                s = a + b + 1
                add = mult * coeff
                for y in range(s + 1):
                    if y > 0:
                        T = tuple(sorted(K + (y,)))
                    else:
                        T = K
                    key = (s - y, T)
                    D[key] = D.get(key, 0) + add
        C = D
        m.append(Q(fact_n * sum(C.values()), factorial(n + d)))
    return m


def krylov_negative_last_pivot(m: list[Q], level: Q, last_idx: int) -> Q:
    size = last_idx + 1
    mat = [[level * m[i + j] - m[i + j + 1] for j in range(size)] for i in range(size)]
    for i in range(last_idx):
        piv = mat[i][i]
        assert piv > 0, f"Pivot {i} not positive: {piv}"
        for j in range(i + 1, size):
            fac = mat[j][i] / piv
            for l in range(i + 1, size):
                mat[j][l] -= fac * mat[i][l]
    return mat[last_idx][last_idx]


# ---------------------------------------------------------------------------
# Certificate A: Three rational Krylov lower bounds (n = 20, 32, 36)
# ---------------------------------------------------------------------------
def verify_cert_A():
    t0 = time.perf_counter()
    targets = {
        20: (Q(3120, 1000), Q(-10, 1000), Q(-9, 1000)),
        32: (Q(3504, 1000), Q(-5, 1000), Q(-4, 1000)),
        36: (Q(3593, 1000), Q(-6, 1000), Q(-5, 1000)),
    }
    pivots = {}
    stab_pivots = {}
    stab_targets = {
        20: (Q(-9, 1000), Q(-8, 1000)),
        32: (Q(-4, 1000), Q(-3, 1000)),
        36: (Q(-5, 1000), Q(-4, 1000)),
    }
    for n, (Ln, lo, hi) in targets.items():
        m = divided_monomial_moments(n, 23)
        last_piv = krylov_negative_last_pivot(m, Ln, 11)
        assert lo < last_piv < hi, f"n={n}: last_piv={float(last_piv)} not in ({lo}, {hi})"
        pivots[n] = last_piv
        slo, shi = stab_targets[n]
        spiv = krylov_negative_last_pivot(m, Ln + Q(1, 10000), 11)
        assert slo < spiv < shi, f"n={n} stability: spiv={float(spiv)} not in ({slo}, {shi})"
        stab_pivots[n] = spiv
    dt = time.perf_counter() - t0
    print(f"[PASS] Cert A (M_20>3.1201, M_32>3.5041, M_36>3.5931 + base) in {dt:.2f}s | stab pivots: "
          + ", ".join(f"n={n}:{float(v):.6f}" for n, v in stab_pivots.items()))


# ---------------------------------------------------------------------------
# Certificate B: Clique collapse through omega <= 36 (33 caps + 560 pairs)
# ---------------------------------------------------------------------------
def E14(z: Q) -> Q:
    s = Q(1)
    term = Q(1)
    for i in range(1, 15):
        term = term * z / i
        s += term
    return s


def cut(lo: int, hi: int, pred) -> int:
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if pred(mid):
            hi = mid
        else:
            lo = mid
    return hi


def size_fn(t: Q, p: int) -> Q:
    j = cut(0, 10000, lambda m: Q(m, 10000) * E14(t * (1 - Q(m, 10000) ** p)) > 1)
    return Q(j, 10000)


def verify_cert_B():
    t0 = time.perf_counter()
    cap_nums = [
        525, 583, 625, 656, 680, 700, 717, 730, 742, 752, 761,
        769, 776, 783, 788, 794, 799, 803, 807, 811, 814, 818,
        821, 824, 826, 829, 831, 834, 836, 838, 840, 842, 843,
    ]
    assert len(cap_nums) == 33
    a = {s: Q(cap_nums[s - 4], 1000) for s in range(4, 37)}

    for s in range(4, 37):
        U = Q(cut(1000, 5000, lambda j: E14(Q(j * (s - 1), 1000 * s)) > s), 1000)
        assert E14(U * Q(s - 1, s)) > s
        z = size_fn(1 / a[s], 1)
        assert 0 < z < 1 and z * E14((1 - z) / a[s]) > 1
        assert (1 - z) * E14(z / ((1 - a[s]) * U)) > 1
        # Stability cap check (blueprint lines 3313-3317)
        c_stab = 1 - Q(1, 10**6) * (1 - a[s])
        assert z * E14(c_stab * (1 - z) / a[s]) > 1, f"stability cap z failed at s={s}"
        assert (1 - z) * E14(c_stab * z / ((1 - a[s]) * U)) > 1, f"stability cap 1-z failed at s={s}"

    L_base = {20: Q(3120, 1000), 32: Q(3504, 1000), 36: Q(3593, 1000)}
    range_bounds = [
        (5, 10, Q(993, 1000)),
        (11, 20, Q(890, 1000)),
        (21, 32, Q(965, 1000)),
        (33, 36, Q(999, 1000)),
    ]
    max_by_range = {rb[:2]: Q(0) for rb in range_bounds}
    pair_count = 0

    for w in range(5, 37):
        L = max(L_base[n] - sum(Q(1, i) for i in range(w + 1, n + 1)) for n in (20, 32, 36) if n >= w)
        A = size_fn(L, 1)
        X = size_fn(L, 2)
        assert 0 < A < 1 and A * E14(L * (1 - A)) > 1
        assert 0 < X < 1 and X * E14(L * (1 - X * X)) > 1
        for s in range(4, w + 1):
            pair_count += 1
            R = (1 - X) ** (-s) - 1 - s * X
            B = s * X * X + R
            max_j = int(1 / (1 - a[s]))  # exact floor for rational 1/(1-a[s])
            for j in range(2, max_j + 1):
                t = min(a[s], Q(j, j + 1))
                P_val = size_fn(L / t, 1)
                assert 0 < P_val < 1 and P_val * E14(L * (1 - P_val) / t) > 1
                B = max(B, s * P_val + R)
                R -= (comb(s + j, j) - 1 - s) * (1 - X) * (X ** j)
            cost = (w - s) * A + B
            assert cost < 1, f"(w={w}, s={s}): cost={float(cost)} >= 1"
            for lo_w, hi_w, bound in range_bounds:
                if lo_w <= w <= hi_w:
                    assert cost < bound, f"(w={w}, s={s}): cost={float(cost)} >= {bound}"
                    if cost > max_by_range[(lo_w, hi_w)]:
                        max_by_range[(lo_w, hi_w)] = cost

    assert pair_count == 560, f"Expected 560 pairs, got {pair_count}"
    dt = time.perf_counter() - t0
    summary = ", ".join(f"w={k[0]}-{k[1]}:{float(v):.6f}" for k, v in max_by_range.items())
    print(f"[PASS] Cert B (33 caps + {pair_count} (w,s) pairs for omega<=36) in {dt:.2f}s | max costs: {summary}")


# ---------------------------------------------------------------------------
# Certificate C: Residual clique bounds 4 <= s <= 9999, w >= 37 (9,996 checks)
# ---------------------------------------------------------------------------
def verify_cert_C():
    t0 = time.perf_counter()
    P = 10**12

    def up(x: Q) -> int:
        return -(-x.numerator * P // x.denominator)

    def down(x: Q) -> int:
        return x.numerator * P // x.denominator

    def log_unit(a: int, b: int) -> int:
        u, v = a - b, a + b
        r, h, z = u, v, 0
        for j in range(17):
            z += 2 * P * r // ((2 * j + 1) * h)
            r *= u * u
            h *= v * v
        return z

    l2 = log_unit(2, 1)

    @cache
    def loglo(n: int) -> int:
        k = n.bit_length() - 1
        return k * l2 + log_unit(n, 1 << k)

    def loghi(n: int) -> int:
        return loglo(n) + 18 * n.bit_length()

    def expplus(y: int) -> int:
        q = P
        for i in range(60, 0, -1):
            q = P + y * q // (P * i)
        return (P * P + q - 1) // q

    def ceiling(a: int, b: int) -> int:
        return (a + b - 1) // b

    def Tlower(W: int) -> int:
        n = W - 1
        a = Q(1, n)
        A = (1 + a) * (Q(loglo(n), P) - Q(578, 1000) + a - a * a / 4)
        B = (Q(loghi(n) - l2, P) - Q(577, 1000) + 2 * a) / (1 - 2 * a)
        return down((1 - a) * A + 2 - (2 * B - Q(14, 100)) / A)

    A_arr = [0] * 41
    max_M = 0
    min_scale = 10 * P
    max_cert = 0
    checked = 0

    for s in range(1, 10000):
        if s == 1:
            A_arr[2] = 2 * P
        else:
            A_arr[2] = min(
                (comb(s + 2, 2) - 1) * P,
                ceiling(P * P * s * (s - 1) ** 2, s * loglo(s) - (s - 1) * P),
            )
        for j in range(3, 41):
            A_arr[j] += A_arr[j - 1] + P
        if s < 4:
            continue
        checked += 1
        W = max(s, 37)
        T = Tlower(W)
        x = expplus(T)
        assert W * x <= 2 * P
        T = loglo(P) - loghi(x)
        assert T > 2 * P
        m = next(i for i in range(8, 160) if 4 * s * loghi(s) * (loghi(i) - loglo(6)) < (s - 1) * (i - 6) * P * P)
        assert m < 160
        # Stability check (blueprint lines 3320-3323)
        assert 4 * s * loghi(s) * (loghi(m) - loglo(6)) * 10**6 * m < (s - 1) * (m - 6) * (10**6 * m - 4) * P * P, (s, m)
        j0 = m // 4
        power = [1]
        for _ in range(40):
            power.append(power[-1] * x)
        F = [0] * 42
        F[41] = 1
        for j in range(40, 1, -1):
            F[j] = F[j + 1] + ceiling(A_arr[j] * (P - x) * power[j - 1], s * (P ** j))
        M_val = F[2]
        for j in range(2, j0 + 1):
            val = expplus(T // (j - 1)) + F[j] - (power[j - 1] // (P ** (j - 2)))
            if val > M_val:
                M_val = val
        tail = expplus(T * (m % 4) // 4) * power[j0 - 1]
        v = expplus(T * 4 // (m - 4)) + F[j0 + 1] + ceiling((A_arr[j0] - s * P) * tail, s * (P ** j0)) - A_arr[j0] * power[j0] // (s * (P ** j0))
        if v > M_val:
            M_val = v
        assert 0 < M_val < P
        scale = 3 * 4 * (s * (P - M_val) + P) // (4 * (m - 4))
        assert scale >= P, (s, m, scale)
        rate = P - M_val + loghi(M_val) - loglo(P)
        assert rate < 0
        y = expplus(-s * rate)
        b = Q(s * M_val, (s + 1) * P)
        cert = up(Q(y, P) * Q(10**6, 23 * isqrt(10**10 * s)) * (1 / (1 - b) + Q(2 * W, 3) * b / (1 - b) ** 2))
        assert cert < P, (s, m, M_val, cert)
        if M_val > max_M:
            max_M = M_val
        if scale < min_scale:
            min_scale = scale
        if cert > max_cert:
            max_cert = cert

    assert checked == 9996
    assert max_M < 730_000_000_000
    assert min_scale > 1_530_000_000_000
    assert max_cert < 666_000_000_000
    dt = time.perf_counter() - t0
    print(f"[PASS] Cert C ({checked} residual s=4..9999 checks) in {dt:.2f}s | max_Pv={max_M}, min_scale={min_scale}, max_cert={max_cert}")


# ---------------------------------------------------------------------------
# Certificate D: Spectral gaps dims 4-5 (rank-one) and dims 5-10 (Bernstein + Krylov)
# ---------------------------------------------------------------------------
def poly_mul(p: list[Q], q: list[Q]) -> list[Q]:
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_add(p: list[Q], q: list[Q]) -> list[Q]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else Q(0)) + (q[i] if i < len(q) else Q(0)) for i in range(n)]


def poly_sub(p: list[Q], q: list[Q]) -> list[Q]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else Q(0)) - (q[i] if i < len(q) else Q(0)) for i in range(n)]


def poly_int01(p: list[Q]) -> Q:
    return sum(c / (i + 1) for i, c in enumerate(p))


def bernstein_min_on_subinterval(U: list[Q], j: int, l: int) -> Q:
    N = len(U) - 1
    while N > 0 and U[N] == 0:
        N -= 1
    a = []
    for i in range(N + 1):
        s = Q(0)
        for h in range(i, N + 1):
            s += U[h] * comb(h, i) * (j ** (h - i)) / (l ** h)
        a.append(s)
    return min(sum(a[i] * Q(comb(u, i), comb(N, i)) for i in range(u + 1)) for u in range(N + 1))


def mat_inv_Q(M: list[list[Q]]) -> list[list[Q]]:
    n = len(M)
    A = [row[:] + [Q(1 if i == j else 0) for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv_row = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv_row] = A[piv_row], A[col]
        piv = A[col][col]
        A[col] = [x / piv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def verify_cert_D():
    t0 = time.perf_counter()
    # Part D1: Rank-one dim 4 & 5 bounds
    u = Q(3859, 10000)
    v = Q(3860, 10000)
    sigma = Q(14, 25)
    # Check a bracket and exp(sigma) < 1 + 2u
    def S12(z: Q) -> Q:
        return sum(z**j / factorial(j) for j in range(13))
    def E12(z: Q) -> Q:
        return S12(z) + (z**13) / (factorial(13) * (1 - z / 14))
    p_fn = lambda t: (1 + 2 * t) / (1 + t)
    assert E12(p_fn(u)) < (1 + u) / u
    assert S12(p_fn(v)) > (1 + v) / v
    assert E12(sigma) < 1 + 2 * u

    N = 2048
    P_scale = 10**10
    h = 0
    Y = {4: 0, 5: 0}
    for j in range(N - 1, -1, -1):
        x = Q(j, N)
        z = Q(j + 1, N)
        term_h = P_scale * v * (1 + v) / (N * (u + x) ** 2 * (1 + u - z))
        h += -(-term_h.numerator // term_h.denominator)
        for k in (4, 5):
            term_y = Q(h * h, P_scale * N) / (1 + (k - 3) * (sigma * x - sigma * sigma * x * x / 2))
            Y[k] += -(-term_y.numerator // term_y.denominator)
    assert 1 + 2 * (1 + 2 * v) * Q(Y[4], P_scale) < Q(1706, 1000)
    assert 1 + 3 * (1 + 2 * v) * Q(Y[5], P_scale) < Q(1980, 1000)

    # Check degree-9 exact Krylov ratios for k=4, 5
    m4 = divided_monomial_moments(4, 9)
    c4 = Q(7, 5)
    r4 = (m4[9] - 2 * c4 * m4[8] + c4 * c4 * m4[7]) / (m4[8] - 2 * c4 * m4[7] + c4 * c4 * m4[6])
    assert r4 == Q(32344540, 17544709)
    m5 = divided_monomial_moments(5, 9)
    c5 = Q(3, 2)
    r5 = (m5[9] - 2 * c5 * m5[8] + c5 * c5 * m5[7]) / (m5[8] - 2 * c5 * m5[7] + c5 * c5 * m5[6])
    assert r5 == Q(16490914, 8236347)

    # Part D2: Dims 5..10 Bernstein + divided-monomial certificates
    sig = Q(109, 100)
    q = Q(63, 100)
    r = Q(33, 100)
    A_c = Q(8965, 10000)
    B_c = Q(8505, 10000)
    C_c = Q(6473, 10000)
    E_poly = [sig**j / factorial(j) for j in range(21)]
    E1 = sum(E_poly)
    H_bound = E1 + (sig**21) / (factorial(21) * (1 - sig / 22))

    U1 = poly_sub(poly_mul(E_poly, [Q(1), -q, r]), [A_c, B_c])
    U2 = poly_sub(poly_mul(E_poly, [Q(1), -q]), [A_c, B_c, -C_c])
    min_U1 = min(bernstein_min_on_subinterval(U1, j, 32) for j in range(32))
    min_U2 = min(bernstein_min_on_subinterval(U2, j, 32) for j in range(32))
    assert min_U1 > Q(4, 10**5), f"min_U1={float(min_U1)}"
    assert min_U2 > Q(7, 10**4), f"min_U2={float(min_U2)}"

    rows = [
        (5, Q(920, 1000), Q(2007, 1000), 7, -150, Q(15, 1000), [-7851946, 47613769, -178994308, 387906936, -474218183, 303503654, -78979759]),
        (6, Q(1100, 1000), Q(2143, 1000), 6, -169, Q(49, 1000), [-8916798, 59098677, -230803804, 508794475, -626676312, 402049754, -104565148]),
        (7, Q(1240, 1000), Q(2262, 1000), 9, -204, Q(56, 1000), [-9358375, 64485237, -257609911, 575998613, -718303973, 466710810, -122938382]),
        (8, Q(1350, 1000), Q(2366, 1000), 8, -2304, Q(38, 1000), [-9719526, 68875172, -279161142, 629953603, -793129727, 521377894, -139220446]),
        (9, Q(1450, 1000), Q(2460, 1000), 9, -142, Q(20, 1000), [-10232815, 74401409, -302620037, 679218927, -848256991, 553225974, -146763217]),
        (10, Q(1540, 1000), Q(2545, 1000), 10, -420, Q(38, 10000), [-10880404, 81672406, -334939547, 751195993, -933783516, 605207176, -159499898]),
    ]

    for k, T_val, M_lb, last_idx, expected_floor_1e6, margin_lb, c_ints in rows:
        p_dim = k - 2
        c = [Q(val, 10**6) for val in c_ints]
        psi = [Q(1)] + c
        # Form G_j for j = 0..16
        J_polys = []
        for j in range(17):
            diag_shift = 1 + T_val * (q - r + r * Q(j, 16))
            mat = [
                [(diag_shift if i == uu else Q(0)) + Q(((-1) ** i) * comb(uu + 1, i + 1), uu + 1) for uu in range(7)]
                for i in range(7)
            ]
            G_j = mat_inv_Q(mat)
            J_poly = [Q(0)] * 15
            J_poly[0] = Q(1)
            for i in range(7):
                for uu in range(7):
                    s_v = sum(G_j[vv][uu] / (i + vv + 2) for vv in range(7))
                    J_poly[i + uu + 2] -= c[i] * c[uu] * s_v
            J_polys.append(J_poly)

        m_val = min(
            bernstein_min_on_subinterval(
                poly_mul(
                    E_poly,
                    poly_add(
                        poly_mul([Q(j + 1), Q(-16)], J_polys[j]),
                        poly_mul([Q(-j), Q(16)], J_polys[j + 1]),
                    ),
                ),
                j,
                16,
            )
            for j in range(16)
        )
        assert m_val > Q(96, 100), f"k={k}: m={float(m_val)}"

        psi2 = poly_mul(psi, psi)
        assert poly_int01(psi2) < 2 * A_c
        V_poly = [A_c, p_dim * B_c, -p_dim * C_c]
        one_minus_V4 = [1 - V_poly[0] / 4, -V_poly[1] / 4, -V_poly[2] / 4]
        W_poly = poly_mul(psi2, E_poly)
        u_acc = Q(0)
        for _ in range(100):
            u_acc += poly_int01(W_poly) / 4
            W_poly = poly_mul(W_poly, one_minus_V4)
        Ustar = (u_acc + 2 * (H_bound - E1)) / (1 - (1 - A_c / 4) ** 100)
        margin = m_val * T_val - p_dim * H_bound * Ustar
        assert margin > margin_lb, f"k={k}: margin={float(margin)} <= {margin_lb}"

        # Krylov lower bound
        m_k = divided_monomial_moments(k, 2 * last_idx + 1)
        piv = krylov_negative_last_pivot(m_k, M_lb, last_idx)
        piv_floor = (piv * 10**6).numerator // (piv * 10**6).denominator
        assert piv < 0 and piv_floor == expected_floor_1e6, f"k={k}: got {piv_floor}, expected {expected_floor_1e6}"

    dt = time.perf_counter() - t0
    print(f"[PASS] Cert D (dims 4-5 rank-one + dims 5-10 Bernstein & Krylov) in {dt:.2f}s")


# ---------------------------------------------------------------------------
# Certificate E: omega = 4 elementary trial F = 1 + 2(1 - sum x_i)
# ---------------------------------------------------------------------------
def verify_cert_E():
    # 4! * I_4(1 + 2*x_0) = 4! * (1/4! + 4*1!/5! + 4*2!/6!) = 1 + 4/5 + 8/30 = 31/15
    I4_scaled = Q(1) + Q(4, 5) + Q(8, 30)
    assert I4_scaled == Q(31, 15)
    # For each coord i, int_0^{x_0+x_i} (1 + 2(x_0+x_i-t)) dt = h + h^2, where h = 1 - sum_{j!=i} x_j.
    # int_{Delta_3} (h + h^2)^2 dx = int_{Delta_3} (h^2 + 2h^3 + h^4)
    # int_{Delta_3} (1 - S)^m = m! / (3+m)! ... wait: (1-S)^m = x_0^m on Delta_3 gives m!/(3+m)!?
    # Wait: int_{Delta_3} (1-S)^m dx = int_0^1 (1-s)^m * (s^2/2!) ds = (m! * 2!) / (3+m)!?
    # Let's compute exact int_0^1 (1-s)^m * s^2 / 2 ds = (1/2) * m! * 2! / (m+3)! = m! / (m+3)!
    # Multiply by 4 coords and by 4!: 4 * 24 * (2!/5! + 2*3!/6! + 4!/7!) = 96*(1/60 + 1/60 + 1/210)
    Jsum_scaled = 4 * 24 * (Q(factorial(2), factorial(5)) + 2 * Q(factorial(3), factorial(6)) + Q(factorial(4), factorial(7)))
    assert Jsum_scaled == Q(128, 35)
    ratio = Jsum_scaled / I4_scaled
    assert ratio == Q(384, 217) and ratio > Q(7, 4)
    print(f"[PASS] Cert E (omega=4 trial F=1+2(1-sum x_i)): ratio = {ratio} > 7/4")


if __name__ == "__main__":
    t_all = time.perf_counter()
    verify_cert_E()
    verify_cert_A()
    verify_cert_B()
    verify_cert_C()
    verify_cert_D()
    print(f"\nALL PURE-RATIONAL PAPER III CERTIFICATES (A-E) PASSED in {time.perf_counter() - t_all:.2f}s!")
