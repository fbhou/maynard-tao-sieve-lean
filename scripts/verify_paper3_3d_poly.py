#!/usr/bin/env python3
"""
Independent exact integer verification of the certified degree-400 Bernstein
polynomial for the 3D top marginal Phi = (1-x-y) P (blueprint_verified.md
lines 1475-1550) and the tensor Bernstein derivative bounds for S_p
(lines 1690-1725).

Uses 100% pure integer arithmetic (zero floats).
"""
if not __debug__:
    raise RuntimeError("Run without -O so all assert checks remain active.")

import time


def verify_3d_certified_poly():
    t0 = time.perf_counter()
    D = 10**60
    # Represent degree-d triangular Bernstein table as list of rows: b[i][j] for 0 <= i <= d, 0 <= j <= d-i
    b = [[D]]  # degree 0: b[0][0] = D

    for n in range(1, 401):
        # Precompute S[i][r] for 0 <= i <= n, 0 <= r <= n-i:
        # S[i][r] = sum_{h=0..r} (n - i - h) * b[i][h]  (b has degree n-1, so b[i][h]=0 if i+h > n-1)
        S = []
        for i in range(n + 1):
            max_r = n - i
            row_S = [0] * (max_r + 1)
            if i < n:
                bi = b[i]
                acc = 0
                # For h = 0 .. n-1-i, (n-i-h)*bi[h]; for h = n-i, (n-i-h)=0.
                for h in range(max_r):
                    acc += (max_r - h) * bi[h]
                    row_S[h] = acc
                row_S[max_r] = acc
            S.append(row_S)

        new_b = []
        for i in range(n + 1):
            row = [0] * (n - i + 1)
            bi = b[i] if i < n else None
            Si = S[i]
            for j in range(n - i + 1):
                r = n - i - j
                bij = bi[j] if (bi is not None and j < n - i) else 0
                num = r * (r + 1) * bij + Si[r] + S[j][r]
                row[j] = (607 * num) // (1000 * n * (r + 1))
            new_b.append(row)
        b = new_b

    dt_iter = time.perf_counter() - t0
    print(f"Degree-400 iteration completed in {dt_iter:.2f}s")

    # Check min(p) > 43/100 + 1/1000 = 431/1000 and max(p) < 149/100
    min_b = min(min(row) for row in b)
    max_b = max(max(row) for row in b)
    assert min_b * 1000 > 431 * D, f"min(p) too small: {min_b / D}"
    assert max_b * 100 < 149 * D, f"max(p) too large: {max_b / D}"

    # Degree 401 U, V ratio check
    n = 401
    S = []
    for i in range(n + 1):
        max_r = n - i
        row_S = [0] * (max_r + 1)
        if i < n:
            bi = b[i]
            acc = 0
            for h in range(max_r):
                acc += (max_r - h) * bi[h]
                row_S[h] = acc
            row_S[max_r] = acc
        S.append(row_S)

    scale40 = 10**40
    min_ratio = None
    max_ratio = None
    for i in range(n + 1):
        bi = b[i] if i < n else None
        bim1 = b[i - 1] if i > 0 else None
        Si = S[i]
        for j in range(n - i + 1):
            r = n - i - j
            bij = bi[j] if (bi is not None and j < n - i) else 0
            U_num = r * (r + 1) * bij + Si[r] + S[j][r]
            V_num = (i * bim1[j] if i > 0 else 0) + (j * bi[j - 1] if (j > 0 and bi is not None) else 0) + r * bij
            assert V_num > 0
            q = (scale40 * U_num) // ((r + 1) * V_num)
            if min_ratio is None or q < min_ratio:
                min_ratio = q
            if max_ratio is None or q > max_ratio:
                max_ratio = q

    lo_lam = min_ratio
    hi_lam = max_ratio + 1
    expected_lo = 16464404872946082141523754415798716799985
    expected_hi = 16464404872946082141523754415799406365756
    assert lo_lam == expected_lo, f"lo_lam={lo_lam} != {expected_lo}"
    assert hi_lam == expected_hi, f"hi_lam={hi_lam} != {expected_hi}"
    print(f"[PASS] Exact 40-digit M_3 enclosure matches blueprint DIGIT-FOR-DIGIT:")
    print(f"       lo = {lo_lam}")
    print(f"       hi = {hi_lam}")

    # Check partial derivative bounds through order 4 (scaled by D)
    limits_num = [507, 517, 804, 16942]
    limits_den = [100, 10, 1, 1]
    max_derivs = []
    for k in range(1, 5):
        worst = 0
        for h in range(k + 1):
            c = b
            for m in range(k):
                d = 400 - m
                if m < h:
                    c = [[d * (c[i + 1][j] - c[i][j]) for j in range(d - i)] for i in range(d)]
                else:
                    c = [[d * (c[i][j + 1] - c[i][j]) for j in range(d - i)] for i in range(d)]
            m_abs = max(max(abs(val) for val in row) for row in c)
            if m_abs > worst:
                worst = m_abs
        assert worst * limits_den[k - 1] < limits_num[k - 1] * D, f"order {k}: {worst / D}"
        max_derivs.append(worst / D)

    print(f"[PASS] 3D polynomial derivative bounds k=1..4: {[round(x, 4) for x in max_derivs]} < [5.07, 51.7, 804, 16942]")
    print(f"Total elapsed: {time.perf_counter() - t0:.2f}s")


if __name__ == "__main__":
    verify_3d_certified_poly()
