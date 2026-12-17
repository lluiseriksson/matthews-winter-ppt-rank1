#!/usr/bin/env python3
"""
Generate publication-grade vector figures (PDF + PNG preview)
for the Matthews-Winter Conjecture 16 paper.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
from matplotlib.lines import Line2D
from matplotlib.patches import Patch
import numpy as np


REPO = Path(__file__).resolve().parent.parent
CERT_PATH = REPO / "verify" / "certificates.json"
FIG_DIR = REPO / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)


def exact_T1_float(x_sorted: np.ndarray, K: int) -> tuple[float, int, float]:
    """Compute exact T(K; lambda) = T_1(K; lambda) for sorted positive amplitudes x."""
    d = len(x_sorted)
    s12 = float(np.sum(x_sorted) ** 2)
    base = (K * s12 - 1.0) / (K * K - 1.0)
    if d <= K:
        return base, 0, 0.0
    c_min = 1 + d - K
    c_star = d
    for c in range(c_min, d):
        m = K + c - d
        theta = float(np.sum(x_sorted[:c])) / m
        if theta <= x_sorted[c] + 1e-15:
            c_star = c
            break
    m = K + c_star - d
    A = float(np.sum(x_sorted[:c_star]))
    B = float(np.sum(x_sorted[:c_star] ** 2))
    delta = (A * A) / m - B
    T = base + (K * delta) / (K * K - 1.0)
    return T, c_star, delta


def exact_T_cat_float(x_sorted: np.ndarray, K: int, C: int) -> float:
    """Compute exact T(CK; lambda otimes u_C) via Theorem 4."""
    s12 = float(np.sum(x_sorted) ** 2)
    _, _, delta = exact_T1_float(x_sorted, K)
    return (C * C * K * s12 - 1.0 + C * K * delta) / (C * C * K * K - 1.0)


def frac_to_float(s: str) -> float:
    return float(Fraction(s))


def make_fig1(certs: dict) -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.labelsize": 10.5,
        "axes.titlesize": 11,
        "legend.fontsize": 8.4,
        "xtick.labelsize": 9.5,
        "ytick.labelsize": 9.5,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.8, 4.95), gridspec_kw={"width_ratios": [1.0, 1.18]}
    )

    # ------------------------------------------------------------------
    # Panel (a): d = 3, K = 2 exact simplex regions (full Delta_2)
    # Note: For K=2, LOCC cannot increase Schmidt rank above 2, so LOCC
    # attains ONLY the boundary edges (lambda_min = 0). Every interior point
    # (d=3) is strictly beyond LOCC.
    # ------------------------------------------------------------------
    N = 750
    h_tri = math.sqrt(3) / 2.0
    u_grid = np.linspace(0.0, 1.0, N)
    v_grid = np.linspace(0.0, h_tri, N)
    U, V = np.meshgrid(u_grid, v_grid)

    l3 = V / h_tri
    l2 = U - 0.5 * l3
    l1 = 1.0 - l2 - l3
    inside = (l1 >= 0.0) & (l2 >= 0.0) & (l3 >= 0.0)

    c1 = np.sqrt(np.clip(l1, 0.0, 1.0))
    c2 = np.sqrt(np.clip(l2, 0.0, 1.0))
    c3 = np.sqrt(np.clip(l3, 0.0, 1.0))
    s12 = (c1 + c2 + c3) ** 2

    arr_s = np.sort(np.stack([c1, c2, c3], axis=-1), axis=-1)
    x1, x2, x3 = arr_s[..., 0], arr_s[..., 1], arr_s[..., 2]
    use_c2 = (x1 + x2) <= x3
    A = np.where(use_c2, x1 + x2, x1 + x2 + x3)
    B = np.where(use_c2, x1 * x1 + x2 * x2, x1 * x1 + x2 * x2 + x3 * x3)
    m = np.where(use_c2, 1.0, 2.0)
    delta = (A * A) / m - B
    T2 = (2.0 * s12 - 1.0 + 2.0 * delta) / 3.0

    # 0 = Direct PPT (interior, T(2) <= 1)
    # 1 = Catalytic PPT (T(2) > 1 and 2^{S_{1/2}} < 2)
    # 2 = Forbidden even with arbitrary catalyst (2^{S_{1/2}} >= 2)
    reg = np.full(U.shape, np.nan)
    reg[inside & (T2 <= 1.0)] = 0.0
    reg[inside & (T2 > 1.0) & (s12 < 2.0)] = 1.0
    reg[inside & (s12 >= 2.0)] = 2.0

    cmap = ListedColormap(["#f7d98c", "#f08a6c", "#e4e6eb"])
    ax1.imshow(
        reg,
        origin="lower",
        extent=[0.0, 1.0, 0.0, h_tri],
        cmap=cmap,
        vmin=-0.5,
        vmax=2.5,
        interpolation="nearest",
        aspect="equal",
    )

    T2_masked = np.where(inside, T2, np.nan)
    s12_masked = np.where(inside, s12, np.nan)
    ax1.contour(U, V, T2_masked, levels=[1.0], colors=["#8f4f00"], linewidths=1.5)
    ax1.contour(U, V, s12_masked, levels=[2.0], colors=["#a61c1c"], linewidths=1.4, linestyles="--")

    # Boundary edges = exact LOCC reachable set (Schmidt rank <= 2)
    ax1.plot([0.0, 1.0, 0.5, 0.0], [0.0, 0.0, h_tri, 0.0], color="#155d9c", lw=2.4, zorder=4)

    # Center point (1/3, 1/3, 1/3)
    ax1.plot(0.5, h_tri / 3.0, "ko", ms=3.5, zorder=5)
    ax1.text(0.5, h_tri / 3.0 - 0.035, r"$(1/3,1/3,1/3)$", ha="center", va="top", fontsize=8.5)
    ax1.text(0.5, h_tri / 3.0 + 0.045, r"$2^{S_{1/2}} = 3$", ha="center", va="bottom", fontsize=8.5, color="#444444")

    # Vertex labels
    ax1.text(-0.01, -0.025, r"$(1,0,0)$", ha="center", va="top", fontsize=9)
    ax1.text(1.01, -0.025, r"$(0,1,0)$", ha="center", va="top", fontsize=9)
    ax1.text(0.5, h_tri + 0.025, r"$(0,0,1)$", ha="center", va="bottom", fontsize=9)

    handles1 = [
        Line2D([0], [0], color="#155d9c", lw=2.4, label=r"LOCC boundary ($\lambda_{\min}=0$)"),
        Patch(facecolor="#f7d98c", edgecolor="#8f4f00", label=r"Direct PPT ($T(2)\leq 1$)"),
        Patch(facecolor="#f08a6c", edgecolor="#a61c1c", label=r"Catalytic PPT ($T(2)>1,\,2^{S_{1/2}}<2$)"),
        Patch(facecolor="#e4e6eb", edgecolor="#666666", label=r"Forbidden ($2^{S_{1/2}} \geq 2$)"),
    ]
    ax1.legend(
        handles=handles1,
        loc="upper center",
        bbox_to_anchor=(0.5, -0.02),
        ncol=2,
        frameon=True,
        facecolor="white",
        edgecolor="#cccccc",
        fontsize=7.8,
        columnspacing=0.9,
        handlelength=1.4,
    )
    ax1.set_xlim(-0.08, 1.08)
    ax1.set_ylim(-0.08, h_tri + 0.08)
    ax1.axis("off")
    ax1.set_title(r"(a) Exact $d=3,\, K=2$ feasibility on $\Delta_2$", pad=8)

    # ------------------------------------------------------------------
    # Panel (b): K=2 envelope, MW Lemma 7 refutation, & exact Certificates
    # ------------------------------------------------------------------
    rng = np.random.default_rng(20261217)
    s12_pts = []
    T2_pts = []
    for alpha in (0.15, 0.35, 0.8, 2.0):
        lam = rng.dirichlet(np.full(4, alpha), size=900)
        xs = np.sort(np.sqrt(lam), axis=1)
        for row in xs:
            T_val, _, _ = exact_T1_float(row, 2)
            s12_pts.append(float(np.sum(row) ** 2))
            T2_pts.append(T_val)

    ax2.scatter(
        s12_pts, T2_pts, s=5, alpha=0.22, color="#4a7fb5", edgecolors="none",
        label=r"Sampled $d=4$ states ($K=2$)",
    )

    s_grid = np.linspace(1.0, 3.6, 400)
    lb = np.maximum((2.0 * s_grid - 1.0) / 3.0, s_grid - 1.0)
    mw_lem7 = s_grid - 1.0
    ub_corr = (3.0 * s_grid - 2.0) / 3.0

    s_viol = np.linspace(1.0, 2.0, 200)
    ax2.fill_between(
        s_viol,
        s_viol - 1.0,
        (3.0 * s_viol - 2.0) / 3.0,
        color="#f8d7da",
        alpha=0.55,
        label=r"MW Lemma 7 violation band",
    )

    ax2.plot(s_grid, ub_corr, color="#6f2c91", lw=1.9, label=r"Thm. 3 upper bound $(3\cdot 2^{S_{1/2}}-2)/3$")
    ax2.plot(s_grid, lb, color="#155d9c", lw=1.8, label=r"Thm. 3 lower bound $\max(\frac{2\cdot 2^{S_{1/2}}-1}{3}, 2^{S_{1/2}}-1)$")
    ax2.plot(s_grid, mw_lem7, color="#c0392b", lw=1.5, ls="--", label=r"Flawed MW Lemma 7 bound $2^{S_{1/2}}-1$")
    ax2.axhline(1.0, color="#333333", lw=1.0, ls=":")
    ax2.text(3.56, 1.03, r"$T=1$ (PPT threshold)", ha="right", va="bottom", fontsize=8.4, color="#333333")

    # Clean, well-separated annotation positions in open white space
    cert_plot = [
        ("cert1_d4_K2_feasible", "Cert 1", "#1a7a3a", "o", (-68, -42)),
        ("cert2_d4_K2_catalysis_Cmin2", "Cert 2", "#d97706", "s", (-78, 8)),
        ("cert3_d4_K2_catalysis_Cmin3_lemma7_refutation", "Cert 3", "#c0392b", "D", (-52, 42)),
        ("cert4_d4_K2_exact_integer_Cmin112", "Cert 4", "#6f2c91", "^", (34, -28)),
        ("cert7_d4_K2_full_saturation_c4", "Cert 7", "#111111", "P", (-54, 18)),
    ]
    for key, lbl, col, mk, offset in cert_plot:
        c = certs[key]
        sx = frac_to_float(c["two_pow_S12"])
        ty = frac_to_float(c["T"])
        ax2.plot(sx, ty, marker=mk, color=col, ms=6.2, mec="white", mew=0.6, zorder=6)
        ax2.annotate(
            lbl,
            xy=(sx, ty),
            xytext=offset,
            textcoords="offset points",
            fontsize=8.3,
            fontweight="bold",
            color=col,
            arrowprops=dict(arrowstyle="->", color=col, lw=0.85, shrinkA=0, shrinkB=3),
            zorder=7,
        )

    ax2.set_xlim(1.0, 3.6)
    ax2.set_ylim(0.25, 2.95)
    ax2.set_xlabel("Exponentiated Rényi-" + r"$1/2$ entropy $2^{S_{1/2}(\lambda)}$")
    ax2.set_ylabel(r"Exact dual SDP value $T(2;\lambda)$")
    ax2.grid(True, alpha=0.25, lw=0.6)
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#cccccc", fontsize=7.6)
    ax2.set_title(r"(b) Exact bounds, Lemma 7 refutation, and Certs 1, 2, 3, 4, 7 ($K=2$)", pad=8)

    fig.tight_layout(w_pad=1.6)
    fig.savefig(FIG_DIR / "fig1_feasibility_regions.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig1_feasibility_regions.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


def make_fig2(certs: dict) -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.labelsize": 10.5,
        "axes.titlesize": 11,
        "legend.fontsize": 8.4,
        "xtick.labelsize": 9.5,
        "ytick.labelsize": 9.5,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.7))

    # ------------------------------------------------------------------
    # Panel (a): Exact T(CK; lambda otimes u_C) vs C + clean inset in upper-right empty space
    # ------------------------------------------------------------------
    C_vals = np.arange(1, 9)
    specs = [
        ("cert2_d4_K2_catalysis_Cmin2", r"Cert 2 ($d=4, K=2, C_{\min}=2$)", "#d97706", "s"),
        ("cert3_d4_K2_catalysis_Cmin3_lemma7_refutation", r"Cert 3 ($d=4, K=2, C_{\min}=3$)", "#c0392b", "D"),
        ("cert5_d5_K3_interior_c4_Cmin2", r"Cert 5 ($d=5, K=3, C_{\min}=2$)", "#155d9c", "o"),
    ]
    for key, lbl, col, mk in specs:
        c = certs[key]
        x_arr = np.array([frac_to_float(v) for v in c["x"]], dtype=float)
        K = int(c["K"])
        cmin = int(c["C_min"])
        T_vals = [exact_T_cat_float(x_arr, K, int(C)) for C in C_vals]
        ax1.plot(C_vals, T_vals, color=col, lw=1.6, marker=mk, ms=5.5, label=lbl)
        ax1.plot(cmin, T_vals[cmin - 1], marker="o", ms=11, mfc="none", mec=col, mew=1.8, zorder=5)

    ax1.axhline(1.0, color="#222222", lw=1.2, ls="--")
    ax1.text(8.18, 1.0022, r"$T=1$", ha="right", va="bottom", fontsize=8.8, color="#222222")
    ax1.set_xticks(C_vals)
    ax1.set_xlim(0.7, 8.3)
    ax1.set_ylim(0.955, 1.066)
    ax1.set_xlabel(r"Maximally entangled catalyst dimension $C$")
    ax1.set_ylabel(r"Catalytic SDP value $T(CK;\,\lambda \otimes u_C)$")
    ax1.grid(True, alpha=0.25, lw=0.6)
    # Place legend in bottom-left empty space
    ax1.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.95, edgecolor="#cccccc", fontsize=7.9)
    ax1.set_title(r"(a) Exact catalytic crossing $T(CK;\,\lambda\otimes u_C) \leq 1$", pad=8)

    # Place Cert 4 inset cleanly in the wide-open upper-right space (above all curves!)
    ax_in = ax1.inset_axes([0.39, 0.54, 0.57, 0.39])
    c4 = certs["cert4_d4_K2_exact_integer_Cmin112"]
    x4 = np.array([frac_to_float(v) for v in c4["x"]], dtype=float)
    C4_grid = np.arange(110, 115)
    T4_grid = [(exact_T_cat_float(x4, 2, int(C)) - 1.0) * 1e6 for C in C4_grid]
    ax_in.plot(C4_grid, T4_grid, color="#6f2c91", lw=1.5, marker="^", ms=5)
    ax_in.axhline(0.0, color="#222222", lw=0.9, ls="--")
    ax_in.plot(112, 0.0, marker="o", ms=9, mfc="none", mec="#6f2c91", mew=1.5)
    ax_in.set_xticks(C4_grid)
    ax_in.set_xlabel(r"Cert 4: $C$", fontsize=7.8, labelpad=1)
    ax_in.set_ylabel(r"$(T-1)\times 10^6$", fontsize=7.8, labelpad=1)
    ax_in.tick_params(labelsize=7.5)
    ax_in.grid(True, alpha=0.25, lw=0.5)
    ax_in.set_title(r"Exact hit $T(224)=1$ at $C_{\min}=112$", fontsize=7.8, pad=3)

    # ------------------------------------------------------------------
    # Panel (b): Theta((K - 2^{S_{1/2}})^{-1}) divergence staircase
    # ------------------------------------------------------------------
    t_star = 3.0 + 2.0 * math.sqrt(3.0)
    t_vals = t_star + np.geomspace(1e-3, 12.0, 2000)
    gaps = []
    cmins = []
    for t in t_vals:
        x = np.array([1.0, 1.0, 1.0, t], dtype=float)
        x = x / np.linalg.norm(x)
        s12 = float(np.sum(x) ** 2)
        g = 2.0 - s12
        _, _, delta = exact_T1_float(x, 2)
        c_star_val = delta / g
        gaps.append(g)
        cmins.append(max(1, math.ceil(c_star_val - 1e-12)))

    gaps_arr = np.array(gaps)
    cmins_arr = np.array(cmins)

    x_lim = np.array([1.0, 1.0, 1.0, t_star], dtype=float)
    x_lim = x_lim / np.linalg.norm(x_lim)
    _, _, delta_star = exact_T1_float(x_lim, 2)

    ax2.step(gaps_arr, cmins_arr, where="post", color="#155d9c", lw=1.7,
             label=r"Exact $C_{\min}(2;\,\lambda_t)$ for $x \propto (1,1,1,t)$")
    ax2.plot(gaps_arr, delta_star / gaps_arr, color="#c0392b", lw=1.4, ls="--",
             label=r"Asymptote $\delta_* / (2 - 2^{S_{1/2}})$ (slope $-1$)")

    # Clean, non-overlapping label positions in open white space
    c_marks = [
        ("cert2_d4_K2_catalysis_Cmin2", "Cert 2", "#d97706", "s", (16, 18)),
        ("cert3_d4_K2_catalysis_Cmin3_lemma7_refutation", "Cert 3", "#c0392b", "D", (-102, -22)),
        ("cert4_d4_K2_exact_integer_Cmin112", "Cert 4", "#6f2c91", "^", (16, 6)),
    ]
    for key, lbl, col, mk, offset in c_marks:
        c = certs[key]
        g = 2.0 - frac_to_float(c["two_pow_S12"])
        cm = int(c["C_min"])
        ax2.plot(g, cm, marker=mk, color=col, ms=7.0, mec="white", mew=0.7, zorder=6)
        ax2.annotate(
            f"{lbl} ($C_{{\\min}}={cm}$)",
            xy=(g, cm),
            xytext=offset,
            textcoords="offset points",
            fontsize=8.2,
            fontweight="bold",
            color=col,
            arrowprops=dict(arrowstyle="->", color=col, lw=0.85, shrinkA=0, shrinkB=3),
            zorder=7,
        )

    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.set_xlim(5e-4, 0.5)
    ax2.set_ylim(0.8, 600.0)
    ax2.set_xlabel(r"Entropy gap $K - 2^{S_{1/2}(\lambda)}$ ($K=2$)")
    ax2.set_ylabel(r"Minimal catalyst dimension $C_{\min}(2;\,\lambda)$")
    ax2.grid(True, which="both", alpha=0.22, lw=0.5)
    ax2.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#cccccc", fontsize=8.0)
    ax2.set_title(r"(b) Exact $\Theta((K-2^{S_{1/2}})^{-1})$ catalyst divergence", pad=8)

    fig.tight_layout(w_pad=1.6)
    fig.savefig(FIG_DIR / "fig2_catalyst_staircase.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig2_catalyst_staircase.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    certs = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    make_fig1(certs)
    make_fig2(certs)
    print("FIGURES_GENERATED_OK")


if __name__ == "__main__":
    main()
