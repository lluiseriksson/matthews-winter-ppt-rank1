#!/usr/bin/env python3
"""
Layer 2: Independent 80-digit working-precision mpmath verification
(certifying < 10^-55 error against exact rational values, reporting 50 verified digits)
for all 7 certificates, all catalytic crossings, and all three full output density
operators (Cert 1 16x16, Cert 2 catalytic 64x64 at C=2, and Cert 6 4x4).
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import mpmath as mp

mp.mp.dps = 80
TOL = mp.mpf("1e-55")
REPO = Path(__file__).resolve().parent.parent
CERT_PATH = REPO / "verify" / "certificates.json"


def frac_to_mpf(s: str) -> mp.mpf:
    f = Fraction(s)
    return mp.mpf(f.numerator) / mp.mpf(f.denominator)


def independent_c_star_mp(x_mp: list[mp.mpf], K: int) -> int:
    """Independently determine c* in 80-digit mpmath arithmetic (without reading JSON c_star)."""
    d = len(x_mp)
    if d <= K:
        return 0
    c_min = 1 + d - K
    for c in range(c_min, d):
        m = K + c - d
        lhs = mp.fsum(x_mp[:c])
        rhs = mp.mpf(m) * x_mp[c]
        if lhs <= rhs + mp.mpf("1e-70"):
            return c
    return d


def build_channel_matrices_mp(K: int, x_mp: list[mp.mpf], C: int = 1):
    """Build exact (Cd)^2 x (Cd)^2 matrices G*, (CK+1)(G*)^Gamma - rho^Gamma, (CK-1)(G*)^Gamma + rho^Gamma."""
    d = len(x_mp)
    d_eff = C * d
    K_eff = C * K
    # Pairwise products y_a y_b = x_i x_j / C (purely rational when x is rational)
    base_idx = [a // C for a in range(d_eff)]
    # Determine c*_eff directly from sorted y_a (independent of scaling theorem)
    sqrtC = mp.sqrt(mp.mpf(C))
    y_mp = [x_mp[base_idx[a]] / sqrtC for a in range(d_eff)]
    c_eff = independent_c_star_mp(y_mp, K_eff)

    if d_eff > K_eff:
        m_eff = K_eff + c_eff - d_eff
        A_eff = mp.fsum(y_mp[:c_eff])
        B_eff = mp.fsum(v * v for v in y_mp[:c_eff])
        theta_eff = A_eff / mp.mpf(m_eff)
        delta_eff = (A_eff * A_eff) / mp.mpf(m_eff) - B_eff
        d_vec = [
            mp.mpf(K_eff) * theta_eff * y_mp[a] if a < c_eff else mp.mpf(K_eff) * y_mp[a] * y_mp[a]
            for a in range(d_eff)
        ]
    else:
        delta_eff = mp.mpf(0)
        d_vec = [mp.mpf(K_eff) * y_mp[a] * y_mp[a] for a in range(d_eff)]

    S12_eff = mp.fsum(y_mp) ** 2
    T_eff = (mp.mpf(K_eff) * S12_eff - 1 + mp.mpf(K_eff) * delta_eff) / mp.mpf(K_eff * K_eff - 1)

    dim = d_eff * d_eff
    G = mp.matrix(dim, dim)
    G_pt = mp.matrix(dim, dim)
    rho_pt = mp.matrix(dim, dim)

    def idx(a: int, b: int) -> int:
        return a * d_eff + b

    # M* block on {|aa>} and off-diagonal blocks on {|ab>, |ba>}
    denom = mp.mpf(K_eff * K_eff - 1)
    for a in range(d_eff):
        for b in range(d_eff):
            yab = (x_mp[base_idx[a]] * x_mp[base_idx[b]]) / mp.mpf(C)
            # rho^Gamma_{(a,b),(b,a)} = y_a y_b
            rho_pt[idx(a, b), idx(b, a)] = yab
            if a == b:
                m_aa = (d_vec[a] - yab) / denom
                G[idx(a, a), idx(a, a)] = m_aa
                G_pt[idx(a, a), idx(a, a)] = m_aa
            else:
                m_ab = -yab / denom
                G[idx(a, a), idx(b, b)] = m_ab
                G_pt[idx(a, b), idx(b, a)] = m_ab
                # Off-diagonal (s*_{ab} + a*_{ab})/2 = K_eff * y_a y_b / (K_eff^2 - 1)
                off_ab = (mp.mpf(K_eff) * yab) / denom
                G[idx(a, b), idx(a, b)] = off_ab
                G_pt[idx(a, b), idx(a, b)] = off_ab

    pad = (mp.mpf(1) - T_eff) / mp.mpf(dim)
    for p in range(dim):
        G[p, p] += pad
        G_pt[p, p] += pad

    P_upper = mp.mpf(K_eff + 1) * G_pt - rho_pt
    P_lower = mp.mpf(K_eff - 1) * G_pt + rho_pt
    return T_eff, c_eff, G, P_upper, P_lower


def main() -> None:
    certs = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    print(f"MPMATH_WORKING_DPS={mp.mp.dps} CERT_TOL={mp.nstr(TOL, 3)}")

    for cname, cdata in certs.items():
        K = int(cdata["K"])
        d = int(cdata["d"])
        x_mp = [frac_to_mpf(s) for s in cdata["x"]]

        # Normalization check
        norm_sq = mp.fsum(v * v for v in x_mp)
        assert abs(norm_sq - 1) < TOL, f"{cname}: norm_sq error"

        # Independent c* computation
        c_star = independent_c_star_mp(x_mp, K)
        assert c_star == int(cdata["c_star"]), f"{cname}: c* mismatch {c_star} != {cdata['c_star']}"

        S12 = mp.fsum(x_mp) ** 2
        assert abs(S12 - frac_to_mpf(cdata["two_pow_S12"])) < TOL

        if d > K:
            m_star = K + c_star - d
            A = mp.fsum(x_mp[:c_star])
            B = mp.fsum(v * v for v in x_mp[:c_star])
            theta = A / mp.mpf(m_star)
            delta = (A * A) / mp.mpf(m_star) - B
            assert abs(theta - frac_to_mpf(cdata["theta_star"])) < TOL
            d_vec = [
                mp.mpf(K) * theta * x_mp[i] if i < c_star else mp.mpf(K) * x_mp[i] * x_mp[i]
                for i in range(d)
            ]
        else:
            delta = mp.mpf(0)
            d_vec = [mp.mpf(K) * x_mp[i] * x_mp[i] for i in range(d)]

        assert abs(delta - frac_to_mpf(cdata["delta"])) < TOL
        T_val = (mp.mpf(K) * S12 - 1 + mp.mpf(K) * delta) / mp.mpf(K * K - 1)
        assert abs(T_val - frac_to_mpf(cdata["T"])) < TOL

        # Build full d x d M* and verify every entry and full spectrum
        M = mp.matrix(d, d)
        denom = mp.mpf(K * K - 1)
        for i in range(d):
            for j in range(d):
                val = -x_mp[i] * x_mp[j]
                if i == j:
                    val += d_vec[i]
                M[i, j] = val / denom
                assert abs(M[i, j] - frac_to_mpf(cdata["M_matrix"][i][j])) < TOL

        evs_M, _ = mp.eigsy(M)
        if d < K:
            assert evs_M[0] > mp.mpf("1e-3"), f"{cname}: expected strictly PD M*"
        else:
            assert abs(evs_M[0]) < TOL and evs_M[1] > mp.mpf("1e-4")

        # Check all catalytic crossing values if present
        for key, val in cdata.items():
            if key.startswith("T_at_C"):
                C_int = int(key[len("T_at_C"):])
                T_cat = (
                    mp.mpf(C_int * C_int * K) * S12 - 1 + mp.mpf(C_int * K) * delta
                ) / mp.mpf(C_int * C_int * K * K - 1)
                assert abs(T_cat - frac_to_mpf(val)) < TOL, f"{cname}.{key} mismatch"

        # Verify full output density operators (16x16, 64x64 catalytic, 4x4)
        ch_msg = ""
        if "full_channel_16x16" in cdata:
            T_eff, _, G, Pu, Pl = build_channel_matrices_mp(K, x_mp, C=1)
            assert abs(T_eff - frac_to_mpf(cdata["full_channel_16x16"]["T_eff"])) < TOL
            tr_G = mp.fsum(G[i, i] for i in range(G.rows))
            assert abs(tr_G - 1) < TOL
            eG, _ = mp.eigsy(G)
            eU, _ = mp.eigsy(Pu)
            eL, _ = mp.eigsy(Pl)
            assert eG[0] > 0 and eU[0] > 0 and eL[0] > 0
            ch_msg = f" | 16x16 min_ev(G*,P+,P-)=({mp.nstr(eG[0], 10)}, {mp.nstr(eU[0], 10)}, {mp.nstr(eL[0], 10)})"
        elif "full_catalytic_channel_64x64" in cdata:
            T_eff, c_eff, G, Pu, Pl = build_channel_matrices_mp(K, x_mp, C=2)
            assert c_eff == 2 * c_star
            assert abs(T_eff - frac_to_mpf(cdata["full_catalytic_channel_64x64"]["T_eff"])) < TOL
            tr_G = mp.fsum(G[i, i] for i in range(G.rows))
            assert abs(tr_G - 1) < TOL
            eG, _ = mp.eigsy(G)
            eU, _ = mp.eigsy(Pu)
            eL, _ = mp.eigsy(Pl)
            assert eG[0] > 0 and eU[0] > 0 and eL[0] > 0
            ch_msg = f" | 64x64_cat min_ev(G*,P+,P-)=({mp.nstr(eG[0], 10)}, {mp.nstr(eU[0], 10)}, {mp.nstr(eL[0], 10)})"
        elif "full_channel_4x4" in cdata:
            T_eff, _, G, Pu, Pl = build_channel_matrices_mp(K, x_mp, C=1)
            assert abs(T_eff - frac_to_mpf(cdata["full_channel_4x4"]["T_eff"])) < TOL
            tr_G = mp.fsum(G[i, i] for i in range(G.rows))
            assert abs(tr_G - 1) < TOL
            eG, _ = mp.eigsy(G)
            eU, _ = mp.eigsy(Pu)
            eL, _ = mp.eigsy(Pl)
            assert eG[0] > 0 and eU[0] > 0 and eL[0] > 0
            ch_msg = f" | 4x4 min_ev(G*,P+,P-)=({mp.nstr(eG[0], 10)}, {mp.nstr(eU[0], 10)}, {mp.nstr(eL[0], 10)})"

        print(f"{cname}: T = {mp.nstr(T_val, 50)}{ch_msg}")

    print("HP_ALL_PASS (80-dps working precision, <1e-55 error, 7/7 certs + 16x16/64x64/4x4 spectra)")


if __name__ == "__main__":
    main()
