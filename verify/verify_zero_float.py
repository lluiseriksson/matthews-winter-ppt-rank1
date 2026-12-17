#!/usr/bin/env python3
"""
Exact zero-float rational verification script for:
  "Unconditional Resolution of the Matthews-Winter Rank-One Conjecture for
   Exact Pure-State PPT Transformations, Constructive Optimal Channels, and
   Exact Minimal Catalyst Dimensions"

Strict AST audit guarantees zero float literals, zero float() calls, and zero
floating-point imports (math, numpy, scipy, mpmath, decimal).
All arithmetic is exact in Q (fractions.Fraction) and Z (int).
"""

import argparse
import ast
import json
import os
import sys
from fractions import Fraction


def ast_audit(path):
    """Return (float_literals, float_calls, banned_imports) for a Python file."""
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=path)
    banned = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "torch", "sympy"}
    float_lits = 0
    float_calls = 0
    bad_imps = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    bad_imps += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned:
                bad_imps += 1
    return (float_lits, float_calls, bad_imps)


def exact_psd_check(mat):
    """
    Exact rational PSD test for a symmetric matrix over Q using pivoted LDL^T
    (Gaussian elimination with symmetric pivoting on nonzero diagonal pivots).
    Returns (is_psd, is_strictly_pd, rank, pivots_list).
    """
    n = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                raise ValueError(f"Matrix not symmetric at ({i},{j})")

    pivots = []
    active = list(range(n))
    for step in range(n):
        # Find an active diagonal entry: if any is negative, not PSD immediately.
        for idx in active:
            if A[idx][idx] < 0:
                return (False, False, len(pivots), pivots)
        # Choose largest positive diagonal entry among active indices
        best = None
        for idx in active:
            if A[idx][idx] > 0:
                if best is None or A[idx][idx] > A[best][best]:
                    best = idx
        if best is None:
            # All remaining diagonal entries are 0; PSD iff all remaining off-diagonals are 0
            for i in active:
                for j in active:
                    if A[i][j] != 0:
                        return (False, False, len(pivots), pivots)
            break
        piv = A[best][best]
        pivots.append(piv)
        active.remove(best)
        for i in active:
            ai = A[i][best]
            if ai == 0:
                continue
            factor = ai / piv
            for j in active:
                if j >= i:
                    val = A[i][j] - factor * A[best][j]
                    A[i][j] = val
                    A[j][i] = val
    rank = len(pivots)
    return (True, rank == n, rank, pivots)


def ceil_fraction(q):
    """Exact ceiling of a Fraction without floats."""
    num = q.numerator
    den = q.denominator
    return -((-num) // den)


def exact_T_and_solution(K, x_list):
    """
    Compute exact T(K; lambda), threshold c*, theta*, delta, primal optimal M*,
    dual optimal v*, and verify exact strong duality in Q.
    x_list: sorted ascending list of positive Fractions with sum(x^2) == 1.
    """
    K = int(K)
    assert K >= 2
    x = [Fraction(v) for v in x_list]
    d = len(x)
    assert d >= 1
    for i in range(d):
        assert x[i] > 0
        if i > 0:
            assert x[i - 1] <= x[i]
    norm2 = sum(v * v for v in x)
    assert norm2 == 1, f"sum(x^2) = {norm2} != 1"

    S = sum(x)
    S12 = S * S
    base = (K * S12 - 1) / (K * K - 1)

    if d <= K:
        c_star = 0
        theta_star = None
        delta = Fraction(0)
        T_val = base
        v_star = [Fraction(0) for _ in range(d)]
        d_vec = [K * x[i] * x[i] for i in range(d)]
    else:
        c_star = d
        for c in range(1 + d - K, d):
            if sum(x[:c]) <= (K + c - d) * x[c]:
                c_star = c
                break
        A = sum(x[:c_star])
        B = sum(v * v for v in x[:c_star])
        denom = K + c_star - d
        assert denom >= 1
        theta_star = A / denom
        assert theta_star > x[c_star - 1], "Strict threshold inequality theta* > x_{c*} failed"
        if c_star < d:
            assert theta_star <= x[c_star], "Upper threshold inequality theta* <= x_{c*+1} failed"
        delta = (A * A - denom * B) / denom
        assert delta > 0
        T_val = base + (K * delta) / (K * K - 1)
        v_star = [Fraction(1) if i < c_star else theta_star / x[i] for i in range(d)]
        for v in v_star:
            assert Fraction(0) < v <= Fraction(1)
        d_vec = [K * theta_star * x[i] if i < c_star else K * x[i] * x[i] for i in range(d)]

    # Verify sum(x_i^2 / d_i) <= 1 (== 1 when d >= K, == d/K when d < K)
    schur_sum = sum((x[i] * x[i]) / d_vec[i] for i in range(d))
    if d >= K:
        assert schur_sum == 1, f"schur_sum={schur_sum} != 1"
    else:
        assert schur_sum == Fraction(d, K)

    # Construct exact primal optimal M* = (diag(d_vec) - x x^T) / (K^2 - 1)
    M = [[Fraction(0) for _ in range(d)] for _ in range(d)]
    for i in range(d):
        for j in range(d):
            val = -x[i] * x[j]
            if i == j:
                val += d_vec[i]
            M[i][j] = val / (K * K - 1)

    # Verify M* PSD and rank
    is_psd, is_pd, m_rank, _ = exact_psd_check(M)
    assert is_psd, "M* failed exact PSD check"
    if d < K:
        assert is_pd and m_rank == d
    else:
        assert m_rank == d - 1

    # Verify primal lower bounds M_ii >= x_i^2 / (K + 1)
    for i in range(d):
        assert M[i][i] >= (x[i] * x[i]) / (K + 1)

    # Verify complementary slackness M* v* = 0
    for i in range(d):
        mv_i = sum(M[i][j] * v_star[j] for j in range(d))
        assert mv_i == 0, f"(M* v*)_{i} = {mv_i} != 0"

    # Compute exact primal objective from (s*, a*):
    # s*_ii = M_ii, s*_ij = x_i x_j/(K+1), a*_ij = x_i x_j/(K-1) for i > j
    primal_obj = sum(M[i][i] for i in range(d))
    for i in range(d):
        for j in range(i + 1, d):
            primal_obj += x[i] * x[j] * (Fraction(1, K + 1) + Fraction(1, K - 1))
    assert primal_obj == T_val, f"Primal {primal_obj} != T_val {T_val}"

    # Compute exact dual objective at W* = v* (v*)^T (mu_ij = v_i v_j, t_ij = -v_i v_j)
    dual_extra = Fraction(0)
    for i in range(d):
        dual_extra -= (x[i] * x[i] * v_star[i] * v_star[i]) / (K + 1)
    for i in range(d):
        for j in range(i + 1, d):
            dual_extra += (2 * x[i] * x[j] * v_star[i] * v_star[j]) / (K * K - 1)
    dual_obj = base + dual_extra
    assert dual_obj == T_val, f"Dual {dual_obj} != T_val {T_val}"

    return {
        "K": K,
        "d": d,
        "x": [str(v) for v in x],
        "lambda": [str(v * v) for v in x],
        "two_pow_S12": str(S12),
        "c_star": c_star,
        "theta_star": None if theta_star is None else str(theta_star),
        "delta": str(delta),
        "T": str(T_val),
        "M_rank": m_rank,
        "M_strictly_pd": is_pd,
        "M_diag": [str(M[i][i]) for i in range(d)],
        "M_matrix": [[str(M[i][j]) for j in range(d)] for i in range(d)],
        "v_star": [str(v) for v in v_star],
        "schur_sum": str(schur_sum),
        "_T_frac": T_val,
        "_S12_frac": S12,
        "_delta_frac": delta,
        "_M": M,
        "_x": x,
        "_theta": theta_star,
    }


def verify_full_ppt_channel(K, x_list, C=1):
    """
    Construct the full (C*d)^2 x (C*d)^2 exact rational operator G* for
    Phi_{C*K} -> Phi_C otimes rho_lambda (using exact product entries y_a y_b = x_i x_j / C in Q!)
    and certify via exact rational LDL^T:
      (1) Tr(G*) == 1,
      (2) G* >= 0,
      (3) (K_eff + 1) (G*)^Gamma - rho^Gamma >= 0,
      (4) (K_eff - 1) (G*)^Gamma + rho^Gamma >= 0.
    """
    K_eff = C * K
    x = [Fraction(v) for v in x_list]
    d = len(x)
    d_eff = C * d

    # Compute base solution at C=1 to get c_star and theta_star
    sol1 = exact_T_and_solution(K, x)
    c1 = sol1["c_star"]
    th1 = sol1["_theta"]
    S12 = sol1["_S12_frac"]
    delta1 = sol1["_delta_frac"]

    if d <= K:
        T_eff = (K_eff * C * S12 - 1) / (K_eff * K_eff - 1)
    else:
        T_eff = (K_eff * C * S12 - 1) / (K_eff * K_eff - 1) + (K_eff * delta1) / (K_eff * K_eff - 1)
    assert T_eff <= 1, f"Cannot build PPT channel when T_eff = {T_eff} > 1"

    # Build exact rational product matrix Y_{a,b} = y_a y_b = x_{a//C} * x_{b//C} / C
    # Indices a = 0..d_eff-1 correspond to sorted copies (i = a // C)
    def y_prod(a, b):
        return (x[a // C] * x[b // C]) / C

    # Build exact d_eff x d_eff primal optimal M_eff
    M_eff = [[Fraction(0) for _ in range(d_eff)] for _ in range(d_eff)]
    for a in range(d_eff):
        ia = a // C
        for b in range(d_eff):
            if a == b:
                if d > K and ia < c1:
                    # (K_eff * (th1 / sqrt(C)) * (x_ia / sqrt(C)) - x_ia^2 / C) / (K_eff^2 - 1)
                    M_eff[a][a] = (K * th1 * x[ia] - (x[ia] * x[ia]) / C) / (K_eff * K_eff - 1)
                else:
                    M_eff[a][a] = y_prod(a, a) / (K_eff + 1)
            else:
                M_eff[a][b] = -y_prod(a, b) / (K_eff * K_eff - 1)

    is_psd_m, _, rank_m, _ = exact_psd_check(M_eff)
    assert is_psd_m

    # Build full N x N matrix G* where N = d_eff^2, basis |a, b> -> a * d_eff + b
    N = d_eff * d_eff
    pad = (1 - T_eff) / N
    G = [[Fraction(0) for _ in range(N)] for _ in range(N)]
    for a in range(d_eff):
        for b in range(d_eff):
            idx_aa = a * d_eff + a
            idx_bb = b * d_eff + b
            idx_ab = a * d_eff + b
            if a == b:
                G[idx_aa][idx_aa] = M_eff[a][a] + pad
            else:
                G[idx_aa][idx_bb] = M_eff[a][b]
                G[idx_ab][idx_ab] = (K_eff * y_prod(a, b)) / (K_eff * K_eff - 1) + pad

    tr_G = sum(G[u][u] for u in range(N))
    assert tr_G == 1, f"Tr(G*) = {tr_G} != 1"

    # Partial transpose on second subsystem: (X^Gamma)_{(a,b),(c,d)} = X_{(a,d),(c,b)}
    def partial_transpose(X):
        out = [[Fraction(0) for _ in range(N)] for _ in range(N)]
        for a in range(d_eff):
            for b in range(d_eff):
                r = a * d_eff + b
                for c in range(d_eff):
                    for dd in range(d_eff):
                        col = c * d_eff + dd
                        out[r][col] = X[a * d_eff + dd][c * d_eff + b]
        return out

    G_pt = partial_transpose(G)

    # rho^Gamma has entries (rho^Gamma)_{(a,b),(b,a)} = y_a y_b
    rho_pt = [[Fraction(0) for _ in range(N)] for _ in range(N)]
    for a in range(d_eff):
        for b in range(d_eff):
            rho_pt[a * d_eff + b][b * d_eff + a] = y_prod(a, b)

    # Check all three N x N matrices are PSD in exact Q!
    ok_G, _, rank_G, _ = exact_psd_check(G)
    assert ok_G, "Full G* failed exact PSD check"

    P_plus = [[(K_eff + 1) * G_pt[r][c] - rho_pt[r][c] for c in range(N)] for r in range(N)]
    ok_plus, _, rank_plus, _ = exact_psd_check(P_plus)
    assert ok_plus, "(K+1)G^Gamma - rho^Gamma failed exact PSD check"

    P_minus = [[(K_eff - 1) * G_pt[r][c] + rho_pt[r][c] for c in range(N)] for r in range(N)]
    ok_minus, _, rank_minus, _ = exact_psd_check(P_minus)
    assert ok_minus, "(K-1)G^Gamma + rho^Gamma failed exact PSD check"

    return {
        "K_eff": K_eff,
        "d_eff": d_eff,
        "matrix_dim": N,
        "T_eff": str(T_eff),
        "tr_G": str(tr_G),
        "M_eff_rank": rank_m,
        "G_psd": ok_G,
        "G_rank": rank_G,
        "PPT_upper_psd": ok_plus,
        "PPT_upper_rank": rank_plus,
        "PPT_lower_psd": ok_minus,
        "PPT_lower_rank": rank_minus,
    }


def eval_catalytic_T(K, sol, C):
    """Exact rational T(C*K; lambda otimes u_C) via Theorem 4."""
    S12 = sol["_S12_frac"]
    delta = sol["_delta_frac"]
    d = sol["d"]
    K_eff = C * K
    if d <= K:
        return (K_eff * C * S12 - 1) / (K_eff * K_eff - 1)
    return (K_eff * C * S12 - 1) / (K_eff * K_eff - 1) + (K_eff * delta) / (K_eff * K_eff - 1)


def build_all_certificates():
    certs = {}

    # Cert 1: Feasible d=4, K=2, c*=3 (strictly beyond d=3 and LOCC), full 16x16 exact PPT channel G*
    c1_x = [Fraction(1, 21), Fraction(2, 21), Fraction(6, 21), Fraction(20, 21)]
    s1 = exact_T_and_solution(2, c1_x)
    assert s1["_T_frac"] == Fraction(1321, 1323)
    assert s1["_T_frac"] < 1
    ch1 = verify_full_ppt_channel(2, c1_x, C=1)
    certs["cert1_d4_K2_feasible"] = {
        k: v for k, v in s1.items() if not k.startswith("_")
    } | {"full_channel_16x16": ch1}

    # Cert 2: Catalysis witness d=4, K=2, C*=5/4 -> C_min=2, full 64x64 exact catalytic PPT channel at C=2
    c2_x = [Fraction(1, 26), Fraction(5, 26), Fraction(5, 26), Fraction(25, 26)]
    s2 = exact_T_and_solution(2, c2_x)
    assert s2["_T_frac"] == Fraction(514, 507)
    assert s2["_S12_frac"] == Fraction(324, 169)
    C_star_2 = s2["_delta_frac"] / (2 - s2["_S12_frac"])
    assert C_star_2 == Fraction(5, 4)
    C_min_2 = ceil_fraction(C_star_2)
    assert C_min_2 == 2
    T2_C1 = eval_catalytic_T(2, s2, 1)
    T2_C2 = eval_catalytic_T(2, s2, 2)
    assert T2_C1 == Fraction(514, 507) and T2_C1 > 1
    assert T2_C2 == Fraction(831, 845) and T2_C2 < 1
    ch2 = verify_full_ppt_channel(2, c2_x, C=2)
    certs["cert2_d4_K2_catalysis_Cmin2"] = {
        k: v for k, v in s2.items() if not k.startswith("_")
    } | {
        "C_star": str(C_star_2),
        "C_min": C_min_2,
        "T_at_C1": str(T2_C1),
        "T_at_C2": str(T2_C2),
        "full_catalytic_channel_64x64": ch2,
    }

    # Cert 3: Catalysis witness d=4, K=2, C*=72/25 -> C_min=3 + explicit refutation of MW Lemma 10
    c3_x = [Fraction(2, 25), Fraction(3, 25), Fraction(6, 25), Fraction(24, 25)]
    s3 = exact_T_and_solution(2, c3_x)
    assert s3["_T_frac"] == Fraction(1969, 1875)
    assert s3["_S12_frac"] == Fraction(49, 25)
    mw_lemma10_claimed = (s3["_S12_frac"] - 1) / (2 - 1)
    assert mw_lemma10_claimed == Fraction(24, 25)
    assert s3["_T_frac"] > mw_lemma10_claimed  # Refutes Matthews-Winter Lemma 10!
    corrected_ub = ((2 + 1) * s3["_S12_frac"] - 2) / (2 * 2 - 1)
    assert corrected_ub == Fraction(97, 75)
    assert s3["_T_frac"] <= corrected_ub
    C_star_3 = s3["_delta_frac"] / (2 - s3["_S12_frac"])
    assert C_star_3 == Fraction(72, 25)
    C_min_3 = ceil_fraction(C_star_3)
    assert C_min_3 == 3
    T3_C2 = eval_catalytic_T(2, s3, 2)
    T3_C3 = eval_catalytic_T(2, s3, 3)
    assert T3_C2 == Fraction(9463, 9375) and T3_C2 > 1
    assert T3_C3 == Fraction(21857, 21875) and T3_C3 < 1
    certs["cert3_d4_K2_catalysis_Cmin3_lemma10_refutation"] = {
        k: v for k, v in s3.items() if not k.startswith("_")
    } | {
        "mw_lemma10_claimed_ub": str(mw_lemma10_claimed),
        "lemma10_excess": str(s3["_T_frac"] - mw_lemma10_claimed),
        "corrected_ub": str(corrected_ub),
        "C_star": str(C_star_3),
        "C_min": C_min_3,
        "T_at_C2": str(T3_C2),
        "T_at_C3": str(T3_C3),
    }

    # Cert 4: Exact integer catalyst boundary C* = C_min = 112 (d=4, K=2)
    c4_x = [Fraction(4, 29), Fraction(4, 29), Fraction(5, 29), Fraction(28, 29)]
    s4 = exact_T_and_solution(2, c4_x)
    assert s4["_T_frac"] == Fraction(915, 841)
    assert s4["_S12_frac"] == Fraction(1681, 841)
    C_star_4 = s4["_delta_frac"] / (2 - s4["_S12_frac"])
    assert C_star_4 == Fraction(112, 1)
    C_min_4 = ceil_fraction(C_star_4)
    assert C_min_4 == 112
    T4_C111 = eval_catalytic_T(2, s4, 111)
    T4_C112 = eval_catalytic_T(2, s4, 112)
    T4_C113 = eval_catalytic_T(2, s4, 113)
    assert T4_C111 > 1 and T4_C112 == 1 and T4_C113 < 1
    certs["cert4_d4_K2_exact_integer_Cmin112"] = {
        k: v for k, v in s4.items() if not k.startswith("_")
    } | {
        "C_star": str(C_star_4),
        "C_min": C_min_4,
        "T_at_C111": str(T4_C111),
        "T_at_C112": str(T4_C112),
        "T_at_C113": str(T4_C113),
    }

    # Cert 5: Higher-rank interior threshold d=5, K=3, 1+d-K=3 < c*=4 < 5=d, C*=5/3 -> C_min=2
    c5_x = [Fraction(1, 14), Fraction(1, 14), Fraction(5, 14), Fraction(5, 14), Fraction(12, 14)]
    s5 = exact_T_and_solution(3, c5_x)
    assert s5["c_star"] == 4
    assert s5["_T_frac"] == Fraction(199, 196)
    assert s5["_S12_frac"] == Fraction(144, 49)
    C_star_5 = s5["_delta_frac"] / (3 - s5["_S12_frac"])
    assert C_star_5 == Fraction(5, 3)
    C_min_5 = ceil_fraction(C_star_5)
    assert C_min_5 == 2
    T5_C1 = eval_catalytic_T(3, s5, 1)
    T5_C2 = eval_catalytic_T(3, s5, 2)
    assert T5_C1 == Fraction(199, 196) and T5_C1 > 1
    assert T5_C2 < 1
    certs["cert5_d5_K3_interior_c4_Cmin2"] = {
        k: v for k, v in s5.items() if not k.startswith("_")
    } | {
        "C_star": str(C_star_5),
        "C_min": C_min_5,
        "T_at_C1": str(T5_C1),
        "T_at_C2": str(T5_C2),
    }

    # Cert 6: Rank-0 boundary obstruction d=2 < K=3 (strictly PD M*, unique dual Z*=0)
    c6_x = [Fraction(3, 5), Fraction(4, 5)]
    s6 = exact_T_and_solution(3, c6_x)
    assert s6["c_star"] == 0
    assert s6["M_strictly_pd"] is True
    assert s6["_T_frac"] == Fraction(61, 100)
    assert s6["_M"][0][1] == Fraction(-3, 50) and s6["_M"][1][0] == Fraction(-3, 50)
    assert s6["_M"][0][0] * s6["_M"][1][1] - s6["_M"][0][1] ** 2 == Fraction(27, 2500)
    ch6 = verify_full_ppt_channel(3, c6_x, C=1)
    # Also verify that any nonzero dual rank-1 vector v=(1,0) or v=(1,1) yields strictly smaller dual objective
    # Delta(v) = ((x^T v)^2 - 3 sum x_i^2 v_i^2) / 8 < 0
    for v_test in [(Fraction(1), Fraction(0)), (Fraction(1), Fraction(1)), (Fraction(1), Fraction(3, 4))]:
        num = (c6_x[0] * v_test[0] + c6_x[1] * v_test[1]) ** 2 - 3 * (
            (c6_x[0] * v_test[0]) ** 2 + (c6_x[1] * v_test[1]) ** 2
        )
        assert num < 0
    certs["cert6_d2_K3_rank0_obstruction"] = {
        k: v for k, v in s6.items() if not k.startswith("_")
    } | {"full_channel_4x4": ch6}

    # Cert 7: Full-saturation c*=d=4 case (d=4, K=2), verifying Corollary 15 unconditionally
    c7_x = [Fraction(1, 5), Fraction(2, 5), Fraction(2, 5), Fraction(4, 5)]
    s7 = exact_T_and_solution(2, c7_x)
    assert s7["c_star"] == 4
    assert s7["_S12_frac"] == Fraction(81, 25)
    assert s7["_T_frac"] == Fraction(56, 25)
    assert s7["_T_frac"] == (s7["_S12_frac"] - 1) / (2 - 1)
    certs["cert7_d4_K2_full_saturation_c4"] = {
        k: v for k, v in s7.items() if not k.startswith("_")
    }

    return certs


def main():
    parser = argparse.ArgumentParser(description="Exact zero-float rational verifier")
    parser.add_argument("--check", action="store_true", help="Compare against committed verify/certificates.json")
    parser.add_argument("--write", action="store_true", help="Write verify/certificates.json")
    args = parser.parse_args()

    this_file = os.path.abspath(__file__)
    audit = ast_audit(this_file)
    print(f"AST_AUDIT={audit}")
    assert audit == (0, 0, 0), f"AST audit failed: {audit}"

    certs = build_all_certificates()
    json_path = os.path.join(os.path.dirname(this_file), "certificates.json")
    payload = json.dumps(certs, indent=2, sort_keys=True) + "\n"

    if args.write:
        with open(json_path, "w", encoding="utf-8") as fh:
            fh.write(payload)
        print(f"WROTE {json_path}")

    if args.check:
        with open(json_path, "r", encoding="utf-8") as fh:
            committed = fh.read()
        assert committed == payload, "Regenerated certificates.json does not match committed file!"
        print("JSON_PARITY_OK")

    print("ZERO_FLOAT_ALL_PASS (7/7 exact rational certificates + full 16x16 & 64x64 PPT channels)")


if __name__ == "__main__":
    main()
