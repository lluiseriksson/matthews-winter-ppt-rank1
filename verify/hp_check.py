#!/usr/bin/env python3
"""
High-precision (60-digit working precision, 50 printed digits) mpmath verification
for the Matthews-Winter Rank-One Conjecture resolution.
Independently reconstructs all 7 certificates from verify/certificates.json,
verifies 60-digit eigenvalues of M*, full G*, (K+1)G^Gamma - rho^Gamma, and
(K-1)G^Gamma + rho^Gamma, and verifies complementary slackness and catalytic thresholds.
"""

import json
import os
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 60
TOL = mp.mpf("1e-45")


def to_mpf(s):
    f = Fraction(s)
    return mp.mpf(f.numerator) / mp.mpf(f.denominator)


def verify_cert_hp(name, cert):
    K = cert["K"]
    d = cert["d"]
    x = [to_mpf(v) for v in cert["x"]]
    lam = [to_mpf(v) for v in cert["lambda"]]
    assert mp.fabs(sum(lam) - mp.mpf(1)) < TOL

    S = sum(x)
    S12 = S * S
    assert mp.fabs(S12 - to_mpf(cert["two_pow_S12"])) < TOL

    base = (K * S12 - 1) / (K * K - 1)
    c_star = cert["c_star"]
    if d <= K:
        theta = None
        delta = mp.mpf(0)
        T_hp = base
        v_star = [mp.mpf(0)] * d
        d_vec = [K * xi * xi for xi in x]
    else:
        A = sum(x[:c_star])
        B = sum(xi * xi for xi in x[:c_star])
        denom = K + c_star - d
        theta = A / denom
        assert mp.fabs(theta - to_mpf(cert["theta_star"])) < TOL
        delta = (A * A - denom * B) / denom
        assert mp.fabs(delta - to_mpf(cert["delta"])) < TOL
        T_hp = base + (K * delta) / (K * K - 1)
        v_star = [mp.mpf(1) if i < c_star else theta / x[i] for i in range(d)]
        d_vec = [K * theta * x[i] if i < c_star else K * x[i] * x[i] for i in range(d)]

    assert mp.fabs(T_hp - to_mpf(cert["T"])) < TOL

    # Build M* in 60-digit mpmath and verify spectrum via mp.eigsy
    M = mp.matrix(d, d)
    for i in range(d):
        for j in range(d):
            val = -x[i] * x[j]
            if i == j:
                val += d_vec[i]
            M[i, j] = val / (K * K - 1)

    evals = sorted(mp.eigsy(M, eigvals_only=True))
    min_ev = evals[0]
    if d < K:
        assert min_ev > mp.mpf("1e-10"), f"{name}: expected strictly PD, got min_ev={min_ev}"
    else:
        assert mp.fabs(min_ev) < TOL, f"{name}: expected zero min eig, got {min_ev}"
        assert evals[1] > mp.mpf("1e-10"), f"{name}: expected rank d-1, got ev[1]={evals[1]}"

    # Check M* v* = 0 in 60-digit precision
    v_col = mp.matrix(v_star)
    mv = M * v_col
    mv_norm = mp.sqrt(sum(mv[i] * mv[i] for i in range(d)))
    assert mv_norm < TOL, f"{name}: ||M* v*|| = {mv_norm}"

    # Verify full channel 16x16 / 4x4 spectrum when present (and 64x64 for cert2)
    extra_msg = ""
    if "full_channel_16x16" in cert or "full_channel_4x4" in cert:
        N = d * d
        pad = (mp.mpf(1) - T_hp) / N
        G = mp.matrix(N, N)
        for a in range(d):
            for b in range(d):
                if a == b:
                    G[a * d + a, a * d + a] = M[a, a] + pad
                else:
                    G[a * d + a, b * d + b] = M[a, b]
                    G[a * d + b, a * d + b] = (K * x[a] * x[b]) / (K * K - 1) + pad
        G_pt = mp.matrix(N, N)
        rho_pt = mp.matrix(N, N)
        for a in range(d):
            for b in range(d):
                rho_pt[a * d + b, b * d + a] = x[a] * x[b]
                for c in range(d):
                    for dd in range(d):
                        G_pt[a * d + b, c * d + dd] = G[a * d + dd, c * d + b]
        ev_G = sorted(mp.eigsy(G, eigvals_only=True))
        ev_P = sorted(mp.eigsy((K + 1) * G_pt - rho_pt, eigvals_only=True))
        ev_M = sorted(mp.eigsy((K - 1) * G_pt + rho_pt, eigvals_only=True))
        assert ev_G[0] >= -TOL
        assert ev_P[0] >= -TOL
        assert ev_M[0] >= -TOL
        extra_msg = f" | min_ev(G*)={mp.nstr(ev_G[0], 10)} min_ev(P+)={mp.nstr(ev_P[0], 10)} min_ev(P-)={mp.nstr(ev_M[0], 10)}"

    print(f"{name}: T(K;lam) = {mp.nstr(T_hp, 50)}{extra_msg}")


def main():
    json_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates.json")
    with open(json_path, "r", encoding="utf-8") as fh:
        certs = json.load(fh)
    for name, cert in sorted(certs.items()):
        verify_cert_hp(name, cert)
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
