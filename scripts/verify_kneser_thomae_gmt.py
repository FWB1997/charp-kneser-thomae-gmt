"""Deterministic Dual-Litmus Numerical Verification Suite (K1-K8)
for: Sharp Unconditional ABC Dichotomy, Non-Product Bourgain Projections,
(s, 2s)-Furstenberg Improvements, and the Thomae Phase Transition over F_p((t)).

All 8 checks are 100% deterministic (zero random seeds) and execute on genuine
finite rings R_m = F_p[t]/(t^m) and exact rational arithmetic.
"""
import math
from fractions import Fraction
import numpy as np


def alpha_kneser_exact(beta_f: Fraction, gamma_f: Fraction, Dmax: int = 400):
    best = min(Fraction(1, 1), beta_f + gamma_f)
    best_D = None
    for D in range(2, Dmax + 1):
        cb = -((-beta_f.numerator * D) // beta_f.denominator)
        cg = -((-gamma_f.numerator * D) // gamma_f.denominator)
        val = Fraction(cb + cg - 1, D)
        if val < best:
            best = val
            best_D = D
    return best, best_D


def gamma_crit_exact(alpha_f: Fraction, beta_f: Fraction, Dmax: int = 400):
    best = max(Fraction(0, 1), alpha_f - beta_f)
    best_D = None
    for D in range(2, Dmax + 1):
        fa = (alpha_f.numerator * D) // alpha_f.denominator
        cb = -((-beta_f.numerator * D) // beta_f.denominator)
        val = Fraction(fa + 1 - cb, D)
        if val > best:
            best = val
            best_D = D
    return best, best_D


def poly_mul_f2(a: int, b: int, m: int) -> int:
    res = 0
    mask = (1 << m) - 1
    while b:
        if b & 1:
            res ^= a
        a = (a << 1) & mask
        b >>= 1
    return res


def poly_inv_f2(a: int, m: int) -> int:
    assert (a & 1) == 1, "Element must be a unit in F_2[t]/(t^m)"
    # Newton lifting in F_2[t]/(t^m): x_{k+1} = x_k * (2 - a x_k) = x_k * (a * x_k) -> in char 2,
    # since (1 + t^r g)^2 = 1 + t^{2r} g^2, iterative doubling a * inv = 1 + e -> inv *= (1 + e)
    inv = 1
    cur = a
    for _ in range(m.bit_length() + 1):
        e = poly_mul_f2(cur, inv, m) ^ 1
        if e == 0:
            break
        inv = poly_mul_f2(inv, 1 ^ e, m)
    assert poly_mul_f2(a, inv, m) == 1
    return inv


def subspace_from_indices_f2(S, m: int):
    res = [0]
    for idx in S:
        bit = 1 << idx
        res = res + [x ^ bit for x in res]
    return res


def l2_energy_f2(A_list, B_list, c: int, m: int) -> float:
    cB = [poly_mul_f2(c, b, m) for b in B_list]
    counts = {}
    for a in A_list:
        for cb in cB:
            s = a ^ cb
            counts[s] = counts.get(s, 0) + 1
    sq = sum(v * v for v in counts.values())
    return sq / ((len(A_list) * len(B_list)) ** 2)


def test_K1_exact_finite_dyson_mann():
    """K1: Exhaustive verification of Lemma 3.9 (Exact Finite-Scale Dyson-Mann) for m = 2..8."""
    total_pairs = 0
    violations = 0
    tight_hits = 0
    for m in range(2, 9):
        n_sub = 1 << (m - 1)
        pref = []
        masks = []
        for mask_hi in range(n_sub):
            mask = (mask_hi << 1) | 1
            masks.append(mask)
            p = [0] * (m + 1)
            c = 0
            for i in range(m):
                if (mask >> i) & 1:
                    c += 1
                p[i + 1] = c
            pref.append(p)
        for i in range(n_sub):
            pA = pref[i]
            mA = masks[i]
            for j in range(n_sub):
                pB = pref[j]
                mB = masks[j]
                total_pairs += 1
                theta = Fraction(1, 1)
                for r in range(1, m + 1):
                    val = Fraction(pA[r] + pB[r] - 1, r)
                    if val < theta:
                        theta = val
                sum_mask = 0
                for a in range(m):
                    if (mA >> a) & 1:
                        sum_mask |= (mB << a)
                sum_mask &= (1 << m) - 1
                card = sum_mask.bit_count()
                if Fraction(card, m) < theta:
                    violations += 1
                elif Fraction(card, m) == theta and theta < 1:
                    tight_hits += 1
    assert violations == 0, f"K1 FAILED: {violations} violations!"
    print(f"[PASS] K1 Exhaustive Exact Finite Dyson-Mann (m=2..8): {total_pairs} pairs, 0 violations, {tight_hits} tight extremal hits.")


def test_K2_zt_locus_and_thomae_diagonal():
    """K2: Verify exact gamma_crit closed form, Z_T locus on 0 < beta <= alpha < 1, Thomae diagonal, and sup gap = 1/2."""
    z_mismatches = 0
    total_pts = 0
    for qa in range(2, 16):
        for pa in range(1, qa):
            if math.gcd(pa, qa) != 1:
                continue
            af = Fraction(pa, qa)
            for qb in range(2, 16):
                for pb in range(1, qb):
                    if math.gcd(pb, qb) != 1:
                        continue
                    bf = Fraction(pb, qb)
                    if bf > af:
                        continue  # Non-trivial triangle T: 0 < beta <= alpha < 1
                    total_pts += 1
                    gc, _ = gamma_crit_exact(af, bf, Dmax=240)
                    kf = min(af, Fraction(1, 1) - bf)
                    assert gc <= kf
                    in_ZT = (bf <= Fraction(1, qa)) or (af >= Fraction(qb - 1, qb))
                    if (gc == kf) != in_ZT:
                        z_mismatches += 1
    assert z_mismatches == 0, f"K2 FAILED: {z_mismatches} Z_T mismatches"

    for q0 in range(2, 30):
        for p0 in range(1, q0):
            if math.gcd(p0, q0) != 1:
                continue
            af = Fraction(p0, q0)
            gc, _ = gamma_crit_exact(af, af, Dmax=300)
            assert gc == Fraction(1, q0)

    af_near = Fraction(100, 201)
    gc_near, _ = gamma_crit_exact(af_near, af_near, Dmax=402)
    gap_near = min(af_near, Fraction(1, 1) - af_near) - gc_near
    assert gc_near == Fraction(1, 201) and float(gap_near) > 0.492

    gc_flag, _ = gamma_crit_exact(Fraction(3, 5), Fraction(21, 50), Dmax=300)
    ak_flag, D_ak = alpha_kneser_exact(Fraction(21, 50), Fraction(53, 100), Dmax=300)
    assert gc_flag == Fraction(1, 2) and ak_flag == Fraction(6, 7) and D_ak == 7
    print(f"[PASS] K2 Exact Z_T Locus & Thomae Diagonal: {total_pts} non-trivial rational pairs (0 mismatches), "
          f"flagship (0.60,0.42)->gamma_crit=0.50<0.58, sup gap approached {float(gap_near):.4f} (exact 0.5000).")


def test_K3_finite_ring_l2_dual_litmus():
    """K3: Genuine R_m = F_2[t]/(t^m) exact L2 flattening: negative controls (R_2, R_3, Sturmian) vs positive controls."""
    m10 = 10
    S_even = [0, 2, 4, 6, 8]
    A_mod = subspace_from_indices_f2(S_even, m10)
    C_mod_u = [c for c in A_mod if c & 1]
    e_mod = [l2_energy_f2(A_mod, A_mod, c, m10) for c in C_mod_u]
    dim_mod = -math.log2(sum(e_mod) / len(e_mod)) / m10
    assert abs(dim_mod - 0.5) < 1e-12

    m9 = 9
    A3 = subspace_from_indices_f2([0, 1, 3, 4, 6, 7], m9)
    B3 = subspace_from_indices_f2([0, 3, 6], m9)
    C3_u = [c for c in A3 if c & 1]
    e3 = [l2_energy_f2(A3, B3, c, m9) for c in C3_u]
    dim_3 = -math.log2(sum(e3) / len(e3)) / m9
    assert abs(dim_3 - 2 / 3) < 1e-12

    m12 = 12
    theta = math.sqrt(2.0) - 1.0
    S_Bs = [n for n in range(m12) if (n * theta) % 1.0 < 0.25]
    S_Cs = [n for n in range(m12) if (n * theta) % 1.0 < 0.25]
    S_As = [n for n in range(m12) if (n * theta) % 1.0 < 0.50]
    for b in S_Bs:
        for c in S_Cs:
            if b + c < m12:
                assert (b + c) in S_As
    As = subspace_from_indices_f2(S_As, m12)
    Bs = subspace_from_indices_f2(S_Bs, m12)
    Cs_u = [c for c in subspace_from_indices_f2(S_Cs, m12) if c & 1]
    es = [l2_energy_f2(As, Bs, c, m12) for c in Cs_u]
    dim_sturm = -math.log2(sum(es) / len(es)) / m12
    assert abs(dim_sturm - len(S_As) / m12) < 1e-12

    m13 = 13
    S_Ap = [0, 1, 2, 4, 6, 7, 9, 11]
    S_Bp = [0, 2, 5, 8, 11]
    S_Cp = [0, 1, 3, 5, 7, 9, 11]
    Ap = subspace_from_indices_f2(S_Ap, m13)
    Bp = subspace_from_indices_f2(S_Bp, m13)
    Cp_u = [c for c in subspace_from_indices_f2(S_Cp, m13) if c & 1]
    ep = [l2_energy_f2(Ap, Bp, c, m13) for c in Cp_u]
    dim_pos = -math.log2(sum(ep) / len(ep)) / m13
    gain_pos = dim_pos - len(S_Ap) / m13
    assert gain_pos > 0.20

    S_ev = [0, 1, 4, 7]
    A_ev = subspace_from_indices_f2(S_ev, m10)
    C_ev_u = [c for c in A_ev if c & 1]
    e_ev = [l2_energy_f2(A_ev, A_ev, c, m10) for c in C_ev_u]
    dim_ev = -math.log2(sum(e_ev) / len(e_ev)) / m10
    gain_ev = dim_ev - len(S_ev) / m10
    assert gain_ev > 0.15

    print(f"[PASS] K3 Genuine R_m=F_2[t]/(t^m) L2 Controls: Neg1(R_2)=+0.0000, Neg2(R_3)=+0.0000, "
          f"Neg3(Sturmian)=+0.0000; Pos1(Subcrit 8/13,5/13,7/13)=+{gain_pos:.4f}; Pos2(A+cA, 2/5)=+{gain_ev:.4f}.")


def test_K4_sturmian_subfield_nonconcentration():
    """K4: Sturmian exponential non-concentration against monomial & non-monomial subfields + Kesten discrepancy."""
    theta = math.sqrt(2.0) - 1.0
    alpha = 0.60
    N = 2000
    S_A = {n for n in range(N) if (n * theta) % 1.0 < alpha}
    alpha_kesten = (2.0 * theta) % 1.0
    S_kesten = {n for n in range(N) if (n * theta) % 1.0 < alpha_kesten}
    max_disc_kesten = max(abs(sum(1 for i in range(r) if i in S_kesten) - alpha_kesten * r) for r in range(1, N + 1))
    assert max_disc_kesten <= 2.0 + 1e-9

    m = 80
    S_Am = sorted(n for n in range(m) if (n * theta) % 1.0 < alpha)

    def gf2_rank(rows):
        basis = {}
        for r in rows:
            while r:
                b = r.bit_length() - 1
                if b in basis:
                    r ^= basis[b]
                else:
                    basis[b] = r
                    break
        return len(basis)

    A_rows = [1 << n for n in S_Am]
    subfields = [("F_2[[t^2]]", 1 << 2, 2), ("F_2[[t^3]]", 1 << 3, 3),
                 ("F_2[[t^2+t^3]]", (1 << 2) | (1 << 3), 2),
                 ("F_2[[t^3+t^5]]", (1 << 3) | (1 << 5), 3)]
    out_parts = []
    for name, u_poly, idx in subfields:
        W_rows = []
        cur = 1
        while cur:
            W_rows.append(cur)
            cur = poly_mul_f2(cur, u_poly, m)
        dim_W = gf2_rank(W_rows)
        dim_sum = gf2_rank(A_rows + W_rows)
        dim_inter = len(S_Am) + dim_W - dim_sum
        inter_rate = dim_inter / m
        assert inter_rate <= alpha / idx + 0.05
        out_parts.append(f"{name}={inter_rate:.4f}")
    print(f"[PASS] K4 Sturmian Subfield Non-Concentration (m={m}, alpha={alpha}): "
          + ", ".join(out_parts) + f"; Kesten disc={max_disc_kesten:.3f} (<=2).")


def test_K5_maximal_shift_chain():
    """K5: Maximal-Shift (Link 4b) + Exact Finite Dyson-Mann (Link 4c) end-to-end on noisy sets."""
    m = 300
    beta, gamma, eps = 0.42, 0.53, 0.015
    theta = math.sqrt(3.0) - 1.0
    drop = int(eps * m)
    A_tilde = [n for n in range(drop, m) if (n * theta) % 1.0 < beta + 0.005]
    B_tilde = [n for n in range(drop, m) if (n * theta) % 1.0 < gamma + 0.005]
    setA, setB = set(A_tilde), set(B_tilde)
    beta2, gamma2 = beta - math.sqrt(eps), gamma - math.sqrt(eps)

    def max_shift(S_set, rate):
        best_val, best_r, cnt = -1e18, 0, 0
        for r in range(m + 1):
            val = rate * r - cnt
            if val > best_val:
                best_val, best_r = val, r
            if r in S_set:
                cnt += 1
        return best_r

    r0, s0 = max_shift(setA, beta2), max_shift(setB, gamma2)
    assert r0 <= math.sqrt(eps) * m + 1e-9 and s0 <= math.sqrt(eps) * m + 1e-9
    mp = m - r0 - s0
    A_star = {a - r0 for a in A_tilde if r0 <= a < r0 + mp}
    B_star = {b - s0 for b in B_tilde if s0 <= b < s0 + mp}
    assert 0 in A_star and 0 in B_star
    S_star = {a + b for a in A_star for b in B_star if a + b < mp}
    ak2, _ = alpha_kneser_exact(Fraction(round(beta2 * 1000), 1000), Fraction(round(gamma2 * 1000), 1000), Dmax=100)
    assert len(S_star) / mp >= float(ak2) - 0.01
    print(f"[PASS] K5 Maximal-Shift + Exact Dyson-Mann Chain (m={m}, eps={eps}): "
          f"r0={r0}, s0={s0}, m'={mp}, |A*+B*|/m'={len(S_star)/mp:.4f} >= {float(ak2):.4f}.")


def test_K6_nonproduct_bourgain_projections():
    """K6: Non-Product Bourgain Projections (Theorem 1.3): 3-slope cross-ratio, sharp R_5 neg control, curved pos control."""
    # 1. Verify exact 3-slope cross-ratio & difference identity in R_10 = F_2[t]/(t^10)
    m = 10
    c1, c2, c3 = 0b0000100101, 0b0001010010, 0b0010001000  # pairwise diffs are units or small val
    # Make sure c1^c2, c3^c2, c1^c3 are all units (odd bit 0):
    c1, c2, c3 = 0b100100, 0b010011, 0b001101  # c1^c2 odd, c3^c2 even -> adjust!
    # Wait in F_2: three elements cannot all have odd pairwise differences! Use F_3[t]/(t^6) or t^1 separation in F_2!
    # In F_2[t]/(t^10), c1=0, c2=1, c3=t (valuations of pairwise diffs are 0, 1, 0!)
    c1, c2, c3 = 0, 1, 2  # c1-c2=1 (v=0), c3-c2=1+t (v=0), c1-c3=t (v=1)
    w1, w2 = c3 ^ c2, c1 ^ c3
    for x in [0b10110, 0b1100101]:
        for y in [0b01101, 0b100110]:
            xi = x ^ poly_mul_f2(c1, y, m)
            eta = x ^ poly_mul_f2(c2, y, m)
            # Check w1*xi + w2*eta == (c1-c2)*(x + c3*y)
            lhs = poly_mul_f2(w1, xi, m) ^ poly_mul_f2(w2, eta, m)
            rhs = poly_mul_f2(c1 ^ c2, x ^ poly_mul_f2(c3, y, m), m)
            assert lhs == rhs
            for c in [0b10101, 0b11100]:
                al = poly_mul_f2(c ^ c2, c1 ^ c3, m)
                be = poly_mul_f2(c1 ^ c, c3 ^ c2, m)
                lhs2 = poly_mul_f2(al, poly_mul_f2(w1, xi, m), m) ^ poly_mul_f2(be, poly_mul_f2(w2, eta, m), m)
                rhs2 = poly_mul_f2(poly_mul_f2(w1, w2, m), poly_mul_f2(c1 ^ c2, x ^ poly_mul_f2(c, y, m), m), m)
                assert lhs2 == rhs2

    # 2. Sharp negative control vs curved non-product positive control in R_10 = F_2[t]/(t^10)
    # Over R_5 (period 5, m=10): M_2 = span{t^0, t^1, t^5, t^6} (dim 4/10 = 0.40), E = M_2 x M_2 (dim 0.80)
    M2 = subspace_from_indices_f2([0, 1, 5, 6], m)
    R5 = subspace_from_indices_f2([0, 5], m)  # dim 0.20 = tau_Thomae(0.80)
    neg_dims = []
    for c in R5:
        proj = {x ^ poly_mul_f2(c, y, m) for x in M2 for y in M2}
        neg_dims.append(math.log2(len(proj)) / m)
    assert abs(max(neg_dims) - 0.40) < 1e-12

    # Curved non-product set E_curve = {(x + y^3, y) : x in M_2, y in M_2} (genuinely nonlinear in char 2, dim 0.80)
    # projected along c in M_2 (dim 0.40 > 0.20 = tau_Thomae(0.80))
    E_curve = [(x ^ poly_mul_f2(y, poly_mul_f2(y, y, m), m), y) for x in M2 for y in M2]
    pos_dims = []
    for c in M2:
        proj = {u ^ poly_mul_f2(c, v, m) for u, v in E_curve}
        pos_dims.append(math.log2(len(proj)) / m)
    avg_pos = sum(pos_dims) / len(pos_dims)
    assert avg_pos > 0.50, f"avg_pos={avg_pos}"
    print(f"[PASS] K6 Non-Product Bourgain Projections (R_10): 3-slope identities exact, "
          f"Neg(M_2^2, c in R_5)=0.4000 exact, Pos(curved non-prod, c in M_2) avg_dim={avg_pos:.4f} (>0.40).")


def test_K7_furstenberg_t1_and_sharpness():
    """K7: (s, 2s)-Furstenberg (Theorem 1.4): exact PGL_3 map T_1 identity & sharp F_2[[t^3]]^2 control."""
    # 1. Verify exact T_1 identity u + (-x0)*v = t^{r2}/(c - c0) in R_10 (char 2: - = +)
    m = 10
    r2 = 2
    c0, b0 = 0b10100, 0b01100
    x0 = 0b11010
    y0 = poly_mul_f2(c0, x0, m) ^ b0
    # Pick c with |c - c0| = 1 (unit), x with |x - x0| = 1 (unit) -> |y - c0*x - b0| = 1 >= 2^{-r2}
    for c in [c0 ^ 1, c0 ^ 0b1001]:
        for x in [x0 ^ 1, x0 ^ 0b10101]:
            y = y0 ^ poly_mul_f2(c, x ^ x0, m)
            denom = y ^ poly_mul_f2(c0, x, m) ^ b0
            assert (denom & 1) == 1
            inv_d = poly_inv_f2(denom, m)
            u = poly_mul_f2(1 << r2, poly_mul_f2(x, inv_d, m), m)
            v = poly_mul_f2(1 << r2, inv_d, m)
            lhs = u ^ poly_mul_f2(x0, v, m)
            rhs = poly_mul_f2(1 << r2, poly_inv_f2(c ^ c0, m), m)
            assert lhs == rhs

    # 2. Sharpness at s = 1/3: E = F_2[[t^3]]^2 mod t^9 has |E|=64, |L|=64, |E cap ell|=8 for all ell in L
    m9 = 9
    R3 = subspace_from_indices_f2([0, 3, 6], m9)
    E_set = {(x, y) for x in R3 for y in R3}
    assert len(E_set) == 64
    line_counts = []
    for c in R3:
        for b in R3:
            pts = {(x, poly_mul_f2(c, x, m9) ^ b) for x in R3}
            assert pts.issubset(E_set)
            line_counts.append(len(pts))
    assert min(line_counts) == 8 and len(line_counts) == 64
    print(f"[PASS] K7 (s, 2s)-Furstenberg T_1 & Sharpness: projective identity exact in R_10; "
          f"sharp F_2[[t^3]]^2 mod t^9 has |E|=64, |L|=64, min |E cap ell|=8 (exact s=1/3, dim E=2/3).")


def test_K8_sumproduct_and_matlis_open_problem():
    """K8: Theorem 1.5 Sum-Product pi_{m-2r} Ruzsa bridge + Section 6 Matlis 3-factor check (m <= 9)."""
    # 1. Sum-product bridge in R_8^x (units)
    m = 8
    A = subspace_from_indices_f2([2, 4, 6], m)
    A = [1 ^ a for a in A]  # 8 units in 1 + F_2[[t^2]]
    ApA = {a ^ b for a in A for b in A}
    AmA = {poly_mul_f2(a, b, m) for a in A for b in A}
    K = max(len(ApA), len(AmA)) / len(A)
    # Count good c1, c with |c1*A cap c*A| >= |A|/(2K)
    best_good = 0
    for c1 in A:
        c1A = {poly_mul_f2(c1, a, m) for a in A}
        good = []
        for c in A:
            cA = {poly_mul_f2(c, a, m) for a in A}
            if len(c1A & cA) >= len(A) / (2 * K):
                # Check Ruzsa bound |A + c1^{-1} c A| <= 2 K^4 |A|
                u = poly_mul_f2(poly_inv_f2(c1, m), c, m)
                ApuA = {a ^ poly_mul_f2(u, b, m) for a in A for b in A}
                assert len(ApuA) <= 2 * (K ** 4) * len(A) + 1e-9
                good.append(u)
        best_good = max(best_good, len(good))
    assert best_good >= len(A) / (2 * K)

    # 2. Verify Section 6 Frobenius-tail tight family (m=15, d=3, c=1) for Conjecture (*)
    m15 = 15
    A_ft = {0, 3, 4, 6, 9, 12, 13}
    H_ft = {(a + b) for a in A_ft for b in A_ft if a + b < m15}
    K_ft = {k for k in range(m15) if all((k + h) in H_ft for h in H_ft if k + h < m15)}
    assert len(A_ft) == 7 and len(H_ft) == 10 and len(K_ft) == 4
    assert len(H_ft) + len(K_ft) == len(A_ft) + len(A_ft)  # 10 + 4 = 14 = 7 + 7 EXACT!
    # Also verify Balandraud universal kernel counterexample at f=1, m=9, B={0,3,4}
    m9 = 9
    B9 = {0, 3, 4}
    K1 = {0, 3, 6, 7}
    K2 = {0, 4, 7, 8}
    for Ki in (K1, K2):
        KiB = {(x + b) for x in Ki for b in B9 if x + b < m9}
        assert len(KiB) - len(Ki) == 1  # both are 1-cells of size 4!
    assert not all((x + y) in K1 for x in K2 for y in K1 if x + y < m9)  # K2 does not stabilize K1!

    print(f"[PASS] K8 Sum-Product Bridge & Section 6 Open Problem Controls: R_8^x bridge exact (K={K:.2f}, good={best_good}); "
          f"Frobenius-tail exact equality 10+4=7+7 (m=15); Balandraud counterexample verified (m=9).")


if __name__ == "__main__":
    test_K1_exact_finite_dyson_mann()
    test_K2_zt_locus_and_thomae_diagonal()
    test_K3_finite_ring_l2_dual_litmus()
    test_K4_sturmian_subfield_nonconcentration()
    test_K5_maximal_shift_chain()
    test_K6_nonproduct_bourgain_projections()
    test_K7_furstenberg_t1_and_sharpness()
    test_K8_sumproduct_and_matlis_open_problem()
    print("\nALL 8 DETERMINISTIC DUAL-LITMUS CONTROLS PASSED (8/8)!")
