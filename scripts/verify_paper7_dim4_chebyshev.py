"""Exact rational verification of Proposition 3.7 (Paper VII):
Tightened 4D norm M_4 and spectral gap gamma_4 = M_4 - M_3 via the
degree-13 Chebyshev Krylov trial h = T_13((2/b) A_4 - I) 1 and Temple's
inequality with b = 1647/1000 > M_3 = lambda_2(A_4).
"""

import time
from fractions import Fraction as Q

from verify_paper3_clique_collapse import divided_monomial_moments


def chebyshev_coeffs(deg: int) -> list[Q]:
    """Return exact polynomial coefficients [c_0, ..., c_deg] of T_deg(x)."""
    t0 = [Q(1)]
    if deg == 0:
        return t0
    t1 = [Q(0), Q(1)]
    if deg == 1:
        return t1
    prev2, prev1 = t0, t1
    for _ in range(2, deg + 1):
        curr = [Q(0)] * (len(prev1) + 1)
        for i, c in enumerate(prev1):
            curr[i + 1] += 2 * c
        for i, c in enumerate(prev2):
            curr[i] -= c
        prev2, prev1 = prev1, curr
    return prev1


def compose_affine(poly: list[Q], alpha: Q, beta: Q) -> list[Q]:
    """Return coefficients of poly(alpha * x + beta) in powers of x."""
    out = [Q(0)] * len(poly)
    pow_poly = [Q(1)]
    for coeff in poly:
        for i, c in enumerate(pow_poly):
            out[i] += coeff * c
        nxt = [Q(0)] * (len(pow_poly) + 1)
        for i, c in enumerate(pow_poly):
            nxt[i] += c * beta
            nxt[i + 1] += c * alpha
        pow_poly = nxt
    return out


def verify_dim4_chebyshev() -> None:
    if __debug__ is False:
        raise RuntimeError("verify_paper7_dim4_chebyshev.py must not run with -O (assertions disabled).")

    t0 = time.perf_counter()
    deg = 13
    b = Q(1647, 1000)

    # Exact rational 4D Krylov moments m_d = 4! <1, A_4^d 1> for 0 <= d <= 2*deg + 2 = 28
    m = divided_monomial_moments(4, 2 * deg + 2)

    # Polynomial coefficients c_j of T_13((2/b) A_4 - I)
    c = compose_affine(chebyshev_coeffs(deg), Q(2) / b, Q(-1))

    # Exact rational inner products scaled by 4!:
    # N0 = 4! ||h||^2, N1 = 4! <h, A_4 h>, N2 = 4! ||A_4 h||^2
    n0 = Q(0)
    n1 = Q(0)
    n2 = Q(0)
    for i, ci in enumerate(c):
        if ci == 0:
            continue
        for j, cj in enumerate(c):
            if cj == 0:
                continue
            p = ci * cj
            n0 += p * m[i + j]
            n1 += p * m[i + j + 1]
            n2 += p * m[i + j + 2]

    assert n0 > 0, "Expected positive norm squared"
    assert n1 > b * n0, "Temple prerequisite N1 > b * N0 failed"

    rayleigh = n1 / n0
    temple = (n2 - b * n1) / (n1 - b * n0)

    # Proposition 3.6 forty-decimal enclosure of M_3: J < 10^40 M_3 < J + 1
    j_m3 = 16464404872946082141523754415798870600762
    m3_lo = Q(j_m3, 10**40)
    m3_hi = Q(j_m3 + 1, 10**40)
    assert m3_hi < b, "Threshold b must strictly exceed M_3"

    m4_lo_target = Q(184540790386, 10**11)
    m4_hi_target = Q(184540798911, 10**11)
    g4_lo_target = Q(19896741656, 10**11)
    g4_hi_target = Q(19896750182, 10**11)

    assert rayleigh > m4_lo_target, f"M4 lower bound failed: {float(rayleigh):.12f}"
    assert temple < m4_hi_target, f"M4 upper bound failed: {float(temple):.12f}"
    assert rayleigh - m3_hi > g4_lo_target, f"gamma4 lower bound failed: {float(rayleigh - m3_hi):.12f}"
    assert temple - m3_lo < g4_hi_target, f"gamma4 upper bound failed: {float(temple - m3_lo):.12f}"

    dt = time.perf_counter() - t0
    print(
        f"[PASS] Paper VII Prop 3.7 (4D deg-13 Chebyshev + Temple) in {dt:.2f}s | "
        f"M4 in ({float(rayleigh):.11f}, {float(temple):.11f}), "
        f"gamma4 in ({float(rayleigh - m3_hi):.11f}, {float(temple - m3_lo):.11f})"
    )


if __name__ == "__main__":
    verify_dim4_chebyshev()
