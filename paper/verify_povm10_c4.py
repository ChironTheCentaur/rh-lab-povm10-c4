#!/usr/bin/env python3
"""
Standalone, zero-dependency, exact-integer verifier for the explicit
10-outcome strictly positive-definite pure-state informationally complete
POVM in C^4 (`GeneralPOVM10C4.lean`).

Uses ONLY Python's standard library (exact `int` and `fractions.Fraction`;
zero floating-point arithmetic anywhere).

Verifies from first principles:
  1. All 6 kernel basis matrices H_0..H_5 and 9 observables A_0..A_8 are
     Hermitian and traceless (Gaussian-integer entries in [-3, 3]).
  2. Exact Frobenius orthogonality <H_a, A_b>_F = 0 for all a in 0..5, b in 0..8.
  3. Exact Gram determinants det(W_6) != 0 and det(W_9) != 0, proving
     dim(V) = 6, dim(W) = 9, and Herm(C^4) = R*I_4 (+) W (+) V.
  4. Exact POVM completeness sum_{r=0}^9 E_r = I_4 where
     E_r = (1/10) I_4 + (1/150) A_r (r=0..8), E_9 = (1/10) I_4 - (1/150) sum A_r.
  5. Exact Sylvester leading principal minors of (150 E_r - 3 I_4) are all
     strictly positive for every r = 0..9, proving E_r > (1/50) I_4 > 0.
  6. Exact integer SOS certificate:
       - G := L L^T + E (56 x 56 integer matrix)
       - E is symmetric and strictly diagonally dominant (min Gershgorin margin > 0),
         hence G = L L^T + E is positive semidefinite.
       - Computing P(t) = sum_{r,c} |minor3(sum_{a=0}^5 t_a H_a)_{r,c}|^2
         DIRECTLY from H_0..H_5 in exact integer polynomial arithmetic,
         v(t)^T G v(t) == 10^6 * (P(t) - (sum_{a=0}^5 t_a^2)^3)
         identically across all 462 degree-6 monomials!
     Hence every nonzero Q in V has rank >= 3, and E_0..E_9 is phase-retrievable
     and pure-state informationally complete on C^4.
"""

import json
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def herm_from_16(coords):
    """Build 4x4 Hermitian matrix with Gaussian-integer entries (re, im) tuples."""
    M = [[(0, 0) for _ in range(4)] for _ in range(4)]
    for i in range(4):
        M[i][i] = (coords[i], 0)
    for idx, (r, c) in enumerate(PAIRS):
        re, im = coords[4 + idx], coords[10 + idx]
        M[r][c] = (re, im)
        M[c][r] = (re, -im)
    return M


def c_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def c_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def c_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def c_conj(a):
    return (a[0], -a[1])


def frob_inner(M, N):
    """Exact Frobenius inner product Re Tr(M^* N) = Tr(M N) for Hermitian M, N."""
    re_sum, im_sum = 0, 0
    for i in range(4):
        for j in range(4):
            pr = c_mul(c_conj(M[i][j]), N[i][j])
            re_sum += pr[0]
            im_sum += pr[1]
    assert im_sum == 0, f"Non-real inner product im={im_sum}"
    return re_sum


def exact_det_real(mat):
    """Exact determinant of an n x n integer matrix via Fraction Gaussian elimination."""
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        det *= A[i][i]
        for r in range(i + 1, n):
            fac = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= fac * A[i][c]
    return det


def exact_det_complex(mat):
    """Exact determinant of an n x n complex-rational matrix (entries (Fraction, Fraction))."""
    n = len(mat)
    A = [[(Fraction(x[0]), Fraction(x[1])) for x in row] for row in mat]

    def cmul(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def csub(a, b):
        return (a[0] - b[0], a[1] - b[1])

    def cdiv(a, b):
        d = b[0] * b[0] + b[1] * b[1]
        return ((a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d)

    det = (Fraction(1), Fraction(0))
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != (0, 0)), None)
        if piv is None:
            return (Fraction(0), Fraction(0))
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = (-det[0], -det[1])
        det = cmul(det, A[i][i])
        for r in range(i + 1, n):
            if A[r][i] == (0, 0):
                continue
            fac = cdiv(A[r][i], A[i][i])
            for c in range(i, n):
                A[r][c] = csub(A[r][c], cmul(fac, A[i][c]))
    return det


def poly_add(p, q):
    out = dict(p)
    for k, v in q.items():
        nv = out.get(k, 0) + v
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def poly_sub(p, q):
    out = dict(p)
    for k, v in q.items():
        nv = out.get(k, 0) - v
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def poly_mul(p, q):
    out = defaultdict(int)
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            out[k] += v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def cpoly_mul(a, b):
    # a, b are pairs (re_poly, im_poly)
    re = poly_sub(poly_mul(a[0], b[0]), poly_mul(a[1], b[1]))
    im = poly_add(poly_mul(a[0], b[1]), poly_mul(a[1], b[0]))
    return (re, im)


def cpoly_add(a, b):
    return (poly_add(a[0], b[0]), poly_add(a[1], b[1]))


def cpoly_sub(a, b):
    return (poly_sub(a[0], b[0]), poly_sub(a[1], b[1]))


def det3_cpoly(M):
    # 3x3 determinant of complex polynomials (re, im)
    t0 = cpoly_mul(M[0][0], cpoly_sub(cpoly_mul(M[1][1], M[2][2]), cpoly_mul(M[1][2], M[2][1])))
    t1 = cpoly_mul(M[0][1], cpoly_sub(cpoly_mul(M[1][0], M[2][2]), cpoly_mul(M[1][2], M[2][0])))
    t2 = cpoly_mul(M[0][2], cpoly_sub(cpoly_mul(M[1][0], M[2][1]), cpoly_mul(M[1][1], M[2][0])))
    return cpoly_add(cpoly_sub(t0, t1), t2)


def main():
    cert_path = Path(__file__).parent / "povm10_c4_cert.json"
    data = json.loads(cert_path.read_text())
    H_coords = data["H_coords"]
    A_coords = data["A_coords"]
    mono3 = [tuple(e) for e in data["mono3"]]
    L_lower = data["L_lower"]
    E_sym = data["E_sym"]

    assert len(H_coords) == 6 and len(A_coords) == 9 and len(mono3) == 56

    Hs = [herm_from_16(v) for v in H_coords]
    As = [herm_from_16(v) for v in A_coords]

    # 1. Hermiticity and tracelessness
    for idx, H in enumerate(Hs):
        tr = sum(H[i][i][0] for i in range(4))
        assert tr == 0, f"H_{idx} trace = {tr}"
        for i in range(4):
            for j in range(4):
                assert H[i][j] == c_conj(H[j][i])
    for idx, A in enumerate(As):
        tr = sum(A[i][i][0] for i in range(4))
        assert tr == 0, f"A_{idx} trace = {tr}"
        for i in range(4):
            for j in range(4):
                assert A[i][j] == c_conj(A[j][i])
    print("[PASS 1/6] All H_0..H_5 and A_0..A_8 are traceless Hermitian Gaussian-integer matrices.")

    # 2. Exact orthogonality <H_a, A_b>_F = 0
    for a in range(6):
        for b in range(9):
            ip = frob_inner(Hs[a], As[b])
            assert ip == 0, f"<H_{a}, A_{b}> = {ip}"
    print("[PASS 2/6] Exact Frobenius orthogonality <H_a, A_b>_F = 0 for all 54 pairs.")

    # 3. Exact Gram determinants (full rank: dim V = 6, dim W = 9, Herm_4 = R I_4 + W + V)
    W6 = [[frob_inner(Hs[a], Hs[b]) for b in range(6)] for a in range(6)]
    W9 = [[frob_inner(As[a], As[b]) for b in range(9)] for a in range(9)]
    detW6 = exact_det_real(W6)
    detW9 = exact_det_real(W9)
    assert detW6 > 0 and detW9 > 0
    print(f"[PASS 3/6] Exact Gram determinants: det(W6) = {detW6} > 0, det(W9) = {detW9} > 0 (full rank 6 + 9 + 1 = 16).")

    # 4 & 5. POVM completeness and strict positive-definiteness with margin > 1/50
    # 150 * E_r = 15 * I_4 + A_r (r=0..8), 150 * E_9 = 15 * I_4 - sum_{r=0}^8 A_r
    # Margin > 1/50 <=> 150 * E_r - 3 * I_4 = 12 * I_4 (+/-) A_r is strictly positive definite!
    A9 = [[(0, 0) for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            A9[i][j] = (-sum(A[i][j][0] for A in As), -sum(A[i][j][1] for A in As))
    A_all = As + [A9]

    # Check completeness sum(150 E_r) == 150 I_4
    for i in range(4):
        for j in range(4):
            s_re = sum((15 if i == j else 0) + M[i][j][0] for M in A_all)
            s_im = sum(M[i][j][1] for M in A_all)
            assert s_re == (150 if i == j else 0) and s_im == 0

    min_shifted_det = None
    for r, M in enumerate(A_all):
        # Shifted matrix S_r = 150 E_r - 3 I_4 = 12 I_4 + M
        S = [[((12 if i == j else 0) + M[i][j][0], M[i][j][1]) for j in range(4)] for i in range(4)]
        for k in range(1, 5):
            sub = [[S[i][j] for j in range(k)] for i in range(k)]
            d_re, d_im = exact_det_complex(sub)
            assert d_im == 0 and d_re > 0, f"r={r} k={k}: det={d_re}+{d_im}i"
            if k == 4:
                min_shifted_det = d_re if min_shifted_det is None else min(min_shifted_det, d_re)
    print(f"[PASS 4/6] Exact POVM completeness sum_{{r=0}}^9 E_r = I_4.")
    print(f"[PASS 5/6] Exact Sylvester criterion on (150 E_r - 3 I_4) for all 10 effects: all leading minors > 0 (min det = {min_shifted_det} > 0), proving lambda_min(E_r) > 1/50.")

    # 6. Exact integer SOS certificate check from scratch
    L = [[0] * 56 for _ in range(56)]
    for i, row in enumerate(L_lower):
        assert len(row) == i + 1
        for j, v in enumerate(row):
            L[i][j] = v

    # Symmetry & strict diagonal dominance of E
    min_dd = None
    for i in range(56):
        for j in range(56):
            assert E_sym[i][j] == E_sym[j][i], f"E asymmetric at ({i},{j})"
        dd = E_sym[i][i] - sum(abs(E_sym[i][j]) for j in range(56) if j != i)
        assert dd > 0, f"E not DD at row {i}: margin {dd}"
        min_dd = dd if min_dd is None else min(min_dd, dd)

    # Form G = L L^T + E and accumulate polynomial v(t)^T G v(t)
    G_poly = defaultdict(int)
    for i in range(56):
        ei = mono3[i]
        for j in range(56):
            g_ij = E_sym[i][j] + sum(L[i][k] * L[j][k] for k in range(min(i, j) + 1))
            if g_ij:
                ej = mono3[j]
                exp6 = tuple(a + b for a, b in zip(ei, ej))
                G_poly[exp6] += g_ij
    G_poly = {k: v for k, v in G_poly.items() if v != 0}

    # Build symbolic Q(t) = sum_{a=0}^5 t_a H_a directly from H_0..H_5
    Q_sym = [[({}, {}) for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            re_p, im_p = {}, {}
            for a in range(6):
                re_v, im_v = Hs[a][i][j]
                e = tuple(1 if u == a else 0 for u in range(6))
                if re_v:
                    re_p[e] = re_v
                if im_v:
                    im_p[e] = im_v
            Q_sym[i][j] = (re_p, im_p)

    # Compute P(t) = sum_{r,c} |minor3(Q(t))_{r,c}|^2 in exact integer polynomials
    P_poly = {}
    for r in range(4):
        rs = [i for i in range(4) if i != r]
        for c in range(4):
            cs = [j for j in range(4) if j != c]
            sub = [[Q_sym[i][j] for j in cs] for i in rs]
            re_m, im_m = det3_cpoly(sub)
            P_poly = poly_add(P_poly, poly_add(poly_mul(re_m, re_m), poly_mul(im_m, im_m)))

    # Compute (sum_{a=0}^5 t_a^2)^3
    s2 = {tuple(2 if u == a else 0 for u in range(6)): 1 for a in range(6)}
    s6 = poly_mul(poly_mul(s2, s2), s2)

    # Compare G_poly == 10^6 * (P_poly - s6) identically across all 462 degree-6 monomials!
    target = {k: 1000000 * v for k, v in poly_sub(P_poly, s6).items()}
    assert G_poly == target, f"Polynomial mismatch! diff keys: {len(set(G_poly) ^ set(target))}"
    print(f"[PASS 6/6] Exact degree-6 SOS polynomial identity verified across all {len(target)}/462 degree-6 monomials!")
    print(f"           G = L L^T + E with E symmetric & strictly diagonally dominant (min Gershgorin margin = {min_dd}).")
    print("\nALL 6 EXACT-INTEGER CHECKS PASSED (ZERO FLOATING POINT, ZERO EXTERNAL DEPENDENCIES).")


if __name__ == "__main__":
    main()
