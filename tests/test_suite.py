#!/usr/bin/env python3
"""
Layer 3: Regression and adversarial pytest suite with certificate-scoped
manuscript parity, branding/hygiene checks, and negative controls.
"""

from __future__ import annotations

import json
import math
import re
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
# 2. Certificate-Scoped Manuscript Parity & Hygiene Gate
# ---------------------------------------------------------------------------

def test_manuscript_certificate_scoped_parity() -> None:
    """Parse Appendix A certificate by certificate and verify every reported value in its own subsection."""
    certs = _load_certs()
    tex = TEX_PATH.read_text(encoding="utf-8")

    # Split Appendix A into individual Certificate 1..7 subsections
    app_idx = tex.index(r"\label{app:certificates}")
    bib_idx = tex.index(r"\begin{thebibliography}")
    appendix = tex[app_idx:bib_idx]

    cert_order = [
        (1, "cert1_d4_K2_feasible"),
        (2, "cert2_d4_K2_catalysis_Cmin2"),
        (3, "cert3_d4_K2_catalysis_Cmin3_lemma10_refutation"),
        (4, "cert4_d4_K2_exact_integer_Cmin112"),
        (5, "cert5_d5_K3_interior_c4_Cmin2"),
        (6, "cert6_d2_K3_rank0_obstruction"),
        (7, "cert7_d4_K2_full_saturation_c4"),
    ]

    blocks: dict[int, str] = {}
    matches = list(re.finditer(r"\\subsection\*\{Certificate (\d+):", appendix))
    assert [int(m.group(1)) for m in matches] == [1, 2, 3, 4, 5, 6, 7]
    for idx, m in enumerate(matches):
        num = int(m.group(1))
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(appendix)
        blocks[num] = appendix[start:end]

    def present_in(block: str, val: str) -> bool:
        if val in block:
            return True
        if "/" in val:
            sign = ""
            body = val
            if body.startswith("-"):
                sign = "-"
                body = body[1:]
            num, den = body.split("/", 1)
            if f"{sign}\\frac{{{num}}}{{{den}}}" in block:
                return True
        return False

    for num, cname in cert_order:
        cdata = certs[cname]
        blk = blocks[num]
        # Check scalar & vector fields inside this specific certificate block
        for key in (
            "two_pow_S12", "theta_star", "delta", "T", "C_star",
            "mw_lemma10_claimed_ub", "lemma10_excess", "corrected_ub",
            "T_at_C1", "T_at_C2", "T_at_C3", "T_at_C111", "T_at_C112", "T_at_C113",
        ):
            if key in cdata and cdata[key] is not None:
                assert present_in(blk, str(cdata[key])), (
                    f"Cert {num} ({cname}): missing {key}={cdata[key]!r} in its subsection"
                )
        for vec_key in ("x", "lambda", "M_diag", "v_star"):
            for item in cdata[vec_key]:
                assert present_in(blk, str(item)), (
                    f"Cert {num} ({cname}): missing {vec_key} entry {item!r} in its subsection"
                )

    # Explicit Cert 6 off-diagonal and determinant check (regression test for UMO-09)
    c6 = certs["cert6_d2_K3_rank0_obstruction"]
    assert c6["M_matrix"] == [["9/100", "-3/50"], ["-3/50", "4/25"]]
    assert "-3/50" in blocks[6]
    assert "27/2500" in blocks[6]
    assert "-3/20" not in blocks[6]


def test_hygiene_and_branding_gate() -> None:
    tex = TEX_PATH.read_text(encoding="utf-8")
    assert "Lluis Eriksson" in tex
    assert "arXiv:0801.4322v2" in tex
    assert "0801.4322v7" not in tex
    for forbidden in ("Llu\u00eds", "\\'i", "/srv/", "--", "\u2013", "\u2014"):
        assert forbidden not in tex, f"Forbidden token {forbidden!r} found in paper/main.tex"

    for pyf in (REPO / "verify").glob("*.py"):
        src = pyf.read_text(encoding="utf-8")
        assert "Llu\u00eds" not in src
        assert "/srv/" not in src


# ---------------------------------------------------------------------------
# 3. Adversarial Negative Controls
# ---------------------------------------------------------------------------

def test_adversarial_primal_M_downward_diag_perturbation() -> None:
    """Subtracting eps = 1e-9 from any diagonal entry of M* (d > K) breaks PSDness along v*."""
    certs = _load_certs()
    eps = Fraction(1, 10**9)
    for cname, cdata in certs.items():
        if cdata["d"] <= cdata["K"]:
            continue
        K = int(cdata["K"])
        d = int(cdata["d"])
        v = [Fraction(s) for s in cdata["v_star"]]
        M = [[Fraction(s) for s in row] for row in cdata["M_matrix"]]
        for i in range(d):
            row_dot = sum(M[i][j] * v[j] for j in range(d))
            assert row_dot == 0, f"{cname}: M* v* != 0 at row {i}"
        for p in range(d):
            assert -eps * v[p] * v[p] < 0


def test_adversarial_catalysis_tightness_at_Cmin_minus_1() -> None:
    """Confirm C = C_min - 1 strictly fails T <= 1 while C = C_min succeeds."""
    certs = _load_certs()
    for cname in (
        "cert2_d4_K2_catalysis_Cmin2",
        "cert3_d4_K2_catalysis_Cmin3_lemma10_refutation",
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


def test_adversarial_lemma10_refutation_and_H_ge_K_violation() -> None:
    """Cert 3, Cert 6, and an H > K example all violate MW Lemma 10 and obey Theorem 3 bounds."""
    certs = _load_certs()
    c3 = certs["cert3_d4_K2_catalysis_Cmin3_lemma10_refutation"]
    T_val = Fraction(c3["T"])
    s12 = Fraction(c3["two_pow_S12"])
    K = int(c3["K"])
    mw_claim = (s12 - 1) / (K - 1)
    corr_ub = ((K + 1) * s12 - 2) / (K * K - 1)
    assert T_val - mw_claim == Fraction(169, 1875) > 0
    assert T_val < corr_ub == Fraction(97, 75)

    # H > K violation: x = (1, 1, 1, 4) / sqrt(19), K = 2 => H = 49/19 > 2, T = 91/57 > 90/57 = H - 1
    x_hgt = np.array([1.0, 1.0, 1.0, 4.0]) / math.sqrt(19.0)
    T_hgt, c_hgt, _ = _exact_T1_float(x_hgt, 2)
    assert c_hgt == 3
    assert abs(T_hgt - 91.0 / 57.0) < 1e-13
    assert T_hgt > 49.0 / 19.0 - 1.0 + 1e-3

    # Cert 6 (d < K) violates MW Lemma 10
    c6 = certs["cert6_d2_K3_rank0_obstruction"]
    T6 = Fraction(c6["T"])
    s12_6 = Fraction(c6["two_pow_S12"])
    K6 = int(c6["K"])
    assert T6 > (s12_6 - 1) / (K6 - 1)
    assert T6 < ((K6 + 1) * s12_6 - 2) / (K6 * K6 - 1)


def test_adversarial_d_lt_K_rank0_finite_grid() -> None:
    """On Cert 6 (d=2 < K=3), all 120 nonzero points of {0,0.1,...,1}^2 lose strictly to Z*=0."""
    c6 = _load_certs()["cert6_d2_K3_rank0_obstruction"]
    x = [Fraction(s) for s in c6["x"]]
    K = int(c6["K"])
    d = int(c6["d"])
    assert d < K
    grid = [Fraction(k, 10) for k in range(0, 11)]
    count = 0
    for v1 in grid:
        for v2 in grid:
            if v1 == 0 and v2 == 0:
                continue
            s_lin = x[0] * v1 + x[1] * v2
            s_sq = x[0] * x[0] * v1 * v1 + x[1] * x[1] * v2 * v2
            delta1 = (s_lin * s_lin - K * s_sq) / (K * K - 1)
            bound = -Fraction(K - d, K * K - 1) * s_sq
            assert delta1 <= bound < 0
            count += 1
    assert count == 120


def test_adversarial_random_full_rank_dual_matrices() -> None:
    """126 randomly sampled full-rank dual feasible (W, u) across d=2..7, K=2..4 never beat T1."""
    rng = np.random.default_rng(20261217)
    checked = 0
    for d in range(2, 8):
        for K in (2, 3, 4):
            for _ in range(7):
                lam = rng.dirichlet(np.ones(d))
                x = np.sort(np.sqrt(lam))
                T1, _, _ = _exact_T1_float(x, K)
                base = (K * float(np.sum(x) ** 2) - 1.0) / (K * K - 1.0)
                opt_excess = T1 - base

                G = rng.normal(size=(d, d))
                W = G @ G.T
                diag_scale = np.sqrt(np.diag(W))
                W = W / np.outer(diag_scale, diag_scale)
                d_diag = rng.uniform(0.05, 1.0, size=d)
                W = W * np.outer(np.sqrt(d_diag), np.sqrt(d_diag))

                u = np.zeros((d, d))
                for i in range(d):
                    for j in range(i):
                        slack = max(0.0, 1.0 - abs(W[i, j]))
                        u[i, j] = rng.uniform(0.0, slack)

                val = -np.sum(np.diag(W) * (x ** 2)) / (K + 1.0)
                for i in range(d):
                    for j in range(i):
                        val += (-2.0 * K * u[i, j] + 2.0 * W[i, j]) * x[i] * x[j] / (K * K - 1.0)

                v = np.sqrt(np.diag(W))
                delta1_v = (float(np.dot(x, v) ** 2) - K * float(np.sum((x * v) ** 2))) / (K * K - 1.0)

                assert val <= delta1_v + 1e-12
                assert delta1_v <= opt_excess + 1e-12
                assert val < delta1_v - 1e-10
                checked += 1
    assert checked == 126


def test_catalysis_scaling_identity_and_degenerate_bounded_family() -> None:
    """Verify c*(CK; lam otimes u_C) == C * c*(K; lam) and Remark 3 bounded-C_min degenerate family."""
    rng = np.random.default_rng(12101)
    certs = _load_certs()
    for cname in (
        "cert1_d4_K2_feasible",
        "cert2_d4_K2_catalysis_Cmin2",
        "cert3_d4_K2_catalysis_Cmin3_lemma10_refutation",
        "cert5_d5_K3_interior_c4_Cmin2",
        "cert7_d4_K2_full_saturation_c4",
    ):
        c = certs[cname]
        x = np.array([float(Fraction(s)) for s in c["x"]], dtype=float)
        K = int(c["K"])
        _, c_star, delta = _exact_T1_float(x, K)
        assert c_star == int(c["c_star"])
        for C in (1, 2, 3, 4, 5):
            y_cat = np.repeat(x / math.sqrt(C), C)
            T_cat_direct, c_cat_direct, delta_cat_direct = _exact_T1_float(y_cat, C * K)
            assert c_cat_direct == C * c_star
            assert abs(delta_cat_direct - delta) < 1e-12
            s12 = float(np.sum(x) ** 2)
            T_cat_formula = (C * C * K * s12 - 1.0 + C * K * delta) / (C * C * K * K - 1.0)
            assert abs(T_cat_direct - T_cat_formula) < 1e-12

    # Remark 3 degenerate family: x(t) propto (4 t^2, 5(1-t), 5(1+t)), K=2 => C_min = 2 as t -> 0+
    for t in (1e-1, 1e-2, 1e-3, 1e-4):
        raw = np.array([4.0 * t * t, 5.0 * (1.0 - t), 5.0 * (1.0 + t)])
        x = raw / np.linalg.norm(raw)
        _, c_star, delta = _exact_T1_float(x, 2)
        H = float(np.sum(x) ** 2)
        assert c_star == 2 and H < 2.0
        ratio = delta / (2.0 - H)
        assert 1.0 < ratio < 2.0
        assert math.ceil(ratio) == 2

    # Random d > K replication tests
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


def test_edge_cases_d1_d_eq_K_and_two_integer_oneshot_cost() -> None:
    """Verify d = 1, d = K closed line segment, and Theorem 3 two-integer K_min bound."""
    for K in (2, 3, 5):
        x = [Fraction(1)]
        c_star, delta = _exact_c_star_and_delta(x, K)
        assert c_star == 0 and delta == 0
        assert Fraction(K - 1, K * K - 1) == Fraction(1, K + 1) < 1

    # d = K = 3 closed line segment
    x = [Fraction(2, 7), Fraction(3, 7), Fraction(6, 7)]
    assert sum(v * v for v in x) == 1
    K = 3
    for frac in (Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(1)):
        alpha = frac * x[0]
        v = [alpha / xi for xi in x]
        assert all(0 <= vi <= 1 for vi in v)
        s_lin = sum(xi * vi for xi, vi in zip(x, v))
        s_sq = sum(xi * xi * vi * vi for xi, vi in zip(x, v))
        assert s_lin * s_lin - K * s_sq == 0

    # Two-integer one-shot cost theorem check across certs
    certs = _load_certs()
    for cdata in certs.values():
        x_arr = np.array([float(Fraction(s)) for s in cdata["x"]], dtype=float)
        H = float(Fraction(cdata["two_pow_S12"]))
        k_lo = math.ceil(H)
        T_hi, _, _ = _exact_T1_float(x_arr, k_lo + 1)
        assert T_hi < 1.0
        if k_lo >= 3:
            T_below, _, _ = _exact_T1_float(x_arr, k_lo - 1)
            assert T_below > 1.0
