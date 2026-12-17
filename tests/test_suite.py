#!/usr/bin/env python3
"""
Layer 3: Comprehensive pytest suite with adversarial negative controls,
exact certificate parity, manuscript parity, and hygiene checks.
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "verify"))

import verify_zero_float as vzf  # noqa: E402


CERT_PATH = REPO / "verify" / "certificates.json"
TEX_PATH = REPO / "paper" / "main.tex"


def _load_certs() -> dict:
    return json.loads(CERT_PATH.read_text(encoding="utf-8"))


def _exact_c_star_and_delta(x_sorted: list[Fraction], K: int) -> tuple[int, Fraction]:
    d = len(x_sorted)
    if d <= K:
        return 0, Fraction(0)
    c_min = 1 + d - K
    c_star = d
    for c in range(c_min, d):
        m = K + c - d
        if sum(x_sorted[:c]) <= m * x_sorted[c]:
            c_star = c
            break
    m_star = K + c_star - d
    A = sum(x_sorted[:c_star])
    B = sum(v * v for v in x_sorted[:c_star])
    return c_star, (A * A) / m_star - B


def _exact_T1_float(x_sorted: np.ndarray, K: int) -> tuple[float, int, float]:
    d = len(x_sorted)
    s12 = float(np.sum(x_sorted) ** 2)
    base = (K * s12 - 1.0) / (K * K - 1.0)
    if d <= K:
        return base, 0, 0.0
    c_min = 1 + d - K
    c_star = d
    for c in range(c_min, d):
        m = K + c - d
        if float(np.sum(x_sorted[:c])) <= m * float(x_sorted[c]) + 1e-14:
            c_star = c
            break
    m_star = K + c_star - d
    A = float(np.sum(x_sorted[:c_star]))
    B = float(np.sum(x_sorted[:c_star] ** 2))
    delta = (A * A) / m_star - B
    return base + (K * delta) / (K * K - 1.0), c_star, delta


# ---------------------------------------------------------------------------
# 1. Zero-Float AST & Certificate Parity
# ---------------------------------------------------------------------------

def test_zero_float_ast_audit() -> None:
    floats, calls, imports = vzf.ast_audit(REPO / "verify" / "verify_zero_float.py")
    assert (floats, calls, imports) == (0, 0, 0)


def test_certificates_exact_regeneration_parity() -> None:
    committed = _load_certs()
    regenerated = vzf.build_all_certificates()
    assert regenerated == committed


# ---------------------------------------------------------------------------
# 2. Manuscript Digit-for-Digit Parity & Hygiene Gate
# ---------------------------------------------------------------------------

def test_manuscript_digit_for_digit_parity() -> None:
    certs = _load_certs()
    tex = TEX_PATH.read_text(encoding="utf-8")

    def present(val: str) -> bool:
        if val in tex:
            return True
        if "/" in val:
            num, den = val.split("/", 1)
            if f"\\frac{{{num}}}{{{den}}}" in tex:
                return True
        return False

    checked = 0
    for cname, cdata in certs.items():
        for key, val in cdata.items():
            if key in ("d", "K", "c_star", "M_rank", "M_strictly_pd", "C_min", "schur_sum"):
                continue
            if isinstance(val, str):
                assert present(val), f"Missing {cname}.{key} = {val!r} in paper/main.tex"
                checked += 1
            elif isinstance(val, list):
                for idx, item in enumerate(val):
                    assert present(str(item)), f"Missing {cname}.{key}[{idx}] = {item!r} in paper/main.tex"
                    checked += 1
    assert checked >= 100


def test_hygiene_and_branding_gate() -> None:
    tex = TEX_PATH.read_text(encoding="utf-8")
    assert "Lluis Eriksson" in tex
    for forbidden in ("Llu\u00eds", "\\'i", "/srv/", "--", "\u2013", "\u2014"):
        assert forbidden not in tex, f"Forbidden token {forbidden!r} found in paper/main.tex"

    for pyf in (REPO / "verify").glob("*.py"):
        src = pyf.read_text(encoding="utf-8")
        assert "Llu\u00eds" not in src
        assert "/srv/" not in src


# ---------------------------------------------------------------------------
# 3. Adversarial Negative Controls
# ---------------------------------------------------------------------------

def test_adversarial_primal_M_tightness() -> None:
    """Subtracting eps > 0 from any diagonal entry of M* (d > K) breaks PSDness."""
    certs = _load_certs()
    eps = Fraction(1, 10**9)
    for cname, cdata in certs.items():
        if cdata["d"] <= cdata["K"]:
            continue
        x = [Fraction(s) for s in cdata["x"]]
        K = int(cdata["K"])
        d = int(cdata["d"])
        v = [Fraction(s) for s in cdata["v_star"]]
        M_diag = [Fraction(s) for s in cdata["M_diag"]]
        # Verify M* v* = 0 identically first
        M = [
            [
                M_diag[i] if i == j else -(x[i] * x[j]) / (K * K - 1)
                for j in range(d)
            ]
            for i in range(d)
        ]
        for i in range(d):
            row_dot = sum(M[i][j] * v[j] for j in range(d))
            assert row_dot == 0, f"{cname}: M* v* != 0 at row {i}"
        # Now perturb each diagonal entry downward by eps and confirm v^T M_pert v < 0
        for p in range(d):
            quad = -eps * v[p] * v[p]
            assert quad < 0, f"{cname}: perturbation at diag {p} failed to break PSD"


def test_adversarial_catalysis_tightness_at_Cmin_minus_1() -> None:
    """Confirm C = C_min - 1 strictly fails T <= 1 while C = C_min succeeds."""
    certs = _load_certs()
    for cname in (
        "cert2_d4_K2_catalysis_Cmin2",
        "cert3_d4_K2_catalysis_Cmin3_lemma7_refutation",
        "cert4_d4_K2_exact_integer_Cmin112",
        "cert5_d5_K3_interior_c4_Cmin2",
    ):
        c = certs[cname]
        K = int(c["K"])
        cmin = int(c["C_min"])
        s12 = Fraction(c["two_pow_S12"])
        delta = Fraction(c["delta"])
        assert cmin >= 2

        def T_cat(C: int) -> Fraction:
            return (C * C * K * s12 - 1 + C * K * delta) / (C * C * K * K - 1)

        assert T_cat(cmin - 1) > 1
        assert T_cat(cmin) <= 1


def test_adversarial_lemma7_refutation() -> None:
    """Cert 3 strictly violates MW Lemma 7 and obeys Theorem 3 upper bound."""
    c3 = _load_certs()["cert3_d4_K2_catalysis_Cmin3_lemma7_refutation"]
    T_val = Fraction(c3["T"])
    s12 = Fraction(c3["two_pow_S12"])
    K = int(c3["K"])
    mw_claim = (s12 - 1) / (K - 1)
    corr_ub = ((K + 1) * s12 - 2) / (K * K - 1)
    assert T_val - mw_claim == Fraction(169, 1875) > 0
    assert T_val < corr_ub == Fraction(97, 75)

    # Also verify d < K states (Cert 6) violate MW Lemma 7
    c6 = _load_certs()["cert6_d2_K3_rank0_obstruction"]
    T6 = Fraction(c6["T"])
    s12_6 = Fraction(c6["two_pow_S12"])
    K6 = int(c6["K"])
    assert T6 > (s12_6 - 1) / (K6 - 1)
    assert T6 < ((K6 + 1) * s12_6 - 2) / (K6 * K6 - 1)


def test_adversarial_d_lt_K_rank0_strict_optimality() -> None:
    """On Cert 6 (d=2 < K=3), every nonzero rank-1 dual vector strictly loses to Z*=0."""
    c6 = _load_certs()["cert6_d2_K3_rank0_obstruction"]
    x = [Fraction(s) for s in c6["x"]]
    K = int(c6["K"])
    d = int(c6["d"])
    assert d < K
    grid = [Fraction(k, 10) for k in range(0, 11)]
    for v1 in grid:
        for v2 in grid:
            if v1 == 0 and v2 == 0:
                continue
            s_lin = x[0] * v1 + x[1] * v2
            s_sq = x[0] * x[0] * v1 * v1 + x[1] * x[1] * v2 * v2
            delta1 = (s_lin * s_lin - K * s_sq) / (K * K - 1)
            bound = -Fraction(K - d, K * K - 1) * s_sq
            assert delta1 <= bound < 0


def test_adversarial_random_full_rank_dual_matrices() -> None:
    """120 randomized full-rank dual feasible (W, u) across d=2..7, K=2..4 never beat T1."""
    rng = np.random.default_rng(20261217)
    checked = 0
    for d in range(2, 8):
        for K in (2, 3, 4):
            for _ in range(7):
                lam = rng.dirichlet(np.ones(d))
                x = np.sort(np.sqrt(lam))
                T1, _, delta = _exact_T1_float(x, K)
                base = (K * float(np.sum(x) ** 2) - 1.0) / (K * K - 1.0)
                opt_excess = T1 - base

                # Generate random PSD W with diag(W) <= 1 (full rank)
                G = rng.normal(size=(d, d))
                W = G @ G.T
                diag_scale = np.sqrt(np.diag(W))
                W = W / np.outer(diag_scale, diag_scale)
                d_diag = rng.uniform(0.05, 1.0, size=d)
                W = W * np.outer(np.sqrt(d_diag), np.sqrt(d_diag))

                # Random u_ij >= 0 obeying u_ij + |W_ij| <= 1
                u = np.zeros((d, d))
                for i in range(d):
                    for j in range(i):
                        slack = max(0.0, 1.0 - abs(W[i, j]))
                        u[i, j] = rng.uniform(0.0, slack)

                # Evaluate Delta(W, u)
                val = -np.sum(np.diag(W) * (x ** 2)) / (K + 1.0)
                for i in range(d):
                    for j in range(i):
                        val += (-2.0 * K * u[i, j] + 2.0 * W[i, j]) * x[i] * x[j] / (K * K - 1.0)

                v = np.sqrt(np.diag(W))
                delta1_v = (float(np.dot(x, v) ** 2) - K * float(np.sum((x * v) ** 2))) / (K * K - 1.0)

                assert val <= delta1_v + 1e-12
                assert delta1_v <= opt_excess + 1e-12
                # Strictly smaller than delta1_v since W is full-rank random and u > 0
                assert val < delta1_v - 1e-10
                checked += 1
    assert checked == 126


def test_catalysis_scaling_identity_explicit_expansion() -> None:
    """Directly verify c*(CK; lambda otimes u_C) == C * c*(K; lambda) and delta invariance."""
    rng = np.random.default_rng(12101)
    # Test on exact rational certificates + random states
    certs = _load_certs()
    for cname in (
        "cert1_d4_K2_feasible",
        "cert2_d4_K2_catalysis_Cmin2",
        "cert3_d4_K2_catalysis_Cmin3_lemma7_refutation",
        "cert5_d5_K3_interior_c4_Cmin2",
        "cert7_d4_K2_full_saturation_c4",
    ):
        c = certs[cname]
        x = np.array([float(Fraction(s)) for s in c["x"]], dtype=float)
        K = int(c["K"])
        T_base, c_star, delta = _exact_T1_float(x, K)
        assert c_star == int(c["c_star"])
        for C in (1, 2, 3, 4, 5):
            y_cat = np.repeat(x / math.sqrt(C), C)
            T_cat_direct, c_cat_direct, delta_cat_direct = _exact_T1_float(y_cat, C * K)
            assert c_cat_direct == C * c_star
            assert abs(delta_cat_direct - delta) < 1e-12
            s12 = float(np.sum(x) ** 2)
            T_cat_formula = (C * C * K * s12 - 1.0 + C * K * delta) / (C * C * K * K - 1.0)
            assert abs(T_cat_direct - T_cat_formula) < 1e-12

    # Random d > K tests
    for d in (3, 4, 5, 6):
        for K in (2, 3):
            if d <= K:
                continue
            for _ in range(5):
                x = np.sort(np.sqrt(rng.dirichlet(np.ones(d))))
                _, c_star, delta = _exact_T1_float(x, K)
                for C in (2, 3, 4):
                    y_cat = np.repeat(x / math.sqrt(C), C)
                    _, c_cat, delta_cat = _exact_T1_float(y_cat, C * K)
                    assert c_cat == C * c_star
                    assert abs(delta_cat - delta) < 1e-12


def test_edge_cases_d1_and_d_eq_K() -> None:
    """Verify exact behavior at d = 1 and d = K (ray of rank-0/rank-1 optimizers)."""
    # d = 1
    for K in (2, 3, 5):
        x = [Fraction(1)]
        c_star, delta = _exact_c_star_and_delta(x, K)
        assert c_star == 0 and delta == 0
        T = Fraction(K - 1, K * K - 1)
        assert T == Fraction(1, K + 1) < 1

    # d = K = 3 with rational x = (2/7, 3/7, 6/7)
    x = [Fraction(2, 7), Fraction(3, 7), Fraction(6, 7)]
    assert sum(v * v for v in x) == 1
    K = 3
    # Every alpha in [0, x[0]] gives v = (alpha/x_i) in [0,1]^3 with Delta_1(v) == 0 identically
    for frac in (Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(1)):
        alpha = frac * x[0]
        v = [alpha / xi for xi in x]
        assert all(0 <= vi <= 1 for vi in v)
        s_lin = sum(xi * vi for xi, vi in zip(x, v))
        s_sq = sum(xi * xi * vi * vi for xi, vi in zip(x, v))
        assert s_lin * s_lin - K * s_sq == 0
