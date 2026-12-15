#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Drug-Resistant TB Dynamics with Immigrants & Media Efficiency Audit
Problem ID: mathematical-drug-resistance-tb-dynamics-4159802526270z
Source: Mulugeta KT, Dawed MY, Teklu SW (2025), Mathematical model analysis of drug resistance
        TB dynamics with immigrants and impact of media efficiency, Scientific Reports 15:42419
        (PMC12660975, PMID:41309726).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    Lam, phi, b, beta, m, omega, c, alpha, delta, gamma, p, theta, rho, mu, d, d1 = sp.symbols(
        "Lam phi b beta m omega c alpha delta gamma p theta rho mu d d1", positive=True
    )
    S, L, I, ID, R = sp.symbols("S L I ID R", nonnegative=True)
    N = S + L + I + ID + R

    fS = b * phi + Lam + rho * R - (1 - m) * beta * S * (I + omega * ID) / N - mu * S
    fL = (1 - c) * (1 - m) * beta * S * (I + omega * ID) / N - (mu + alpha + delta) * L
    fI = c * (1 - m) * beta * S * (I + omega * ID) / N + alpha * L + (1 - b) * phi - (mu + gamma + d) * I
    fID = (1 - p) * gamma * I - (theta + d1 + mu) * ID
    fR = delta * L + p * gamma * I + theta * ID - (mu + rho) * R

    # 1. Total population balance & DFEP erratum audit
    dN = sp.simplify(fS + fL + fI + fID + fR)
    assert sp.simplify(dN - (phi + Lam - mu * N - d * I - d1 * ID)) == 0

    dfep = {S: (b * phi + Lam) / mu, L: 0, I: 0, ID: 0, R: 0}
    assert sp.simplify(fS.subs(dfep)) == 0
    assert sp.simplify(fL.subs(dfep)) == 0
    assert sp.simplify(fID.subs(dfep)) == 0
    assert sp.simplify(fR.subs(dfep)) == 0
    fI_at_dfep = sp.simplify(fI.subs(dfep))
    assert sp.simplify(fI_at_dfep - (1 - b) * phi) == 0

    # 2. Next-generation matrix F V^-1 & R_0 (exact at b = 1)
    k1 = mu + alpha + delta
    k2 = mu + gamma + d
    k3 = mu + theta + d1
    F = sp.Matrix([
        [0, (1 - c) * (1 - m) * beta, (1 - c) * (1 - m) * beta * omega],
        [0, c * (1 - m) * beta, c * (1 - m) * beta * omega],
        [0, 0, 0],
    ])
    V = sp.Matrix([
        [k1, 0, 0],
        [-alpha, k2, 0],
        [0, -(1 - p) * gamma, k3],
    ])
    FVinv = sp.simplify(F * V.inv())
    R0 = (1 - m) * beta * (alpha + c * (mu + delta)) * (k3 + (1 - p) * omega * gamma) / (k1 * k2 * k3)
    assert sp.simplify(FVinv.trace() - R0) == 0
    assert FVinv.rank() == 1

    # Exact media-efficacy derivative & normalized sensitivity index
    dR0_dm = sp.simplify(sp.diff(R0, m))
    assert sp.simplify(dR0_dm + R0 / (1 - m)) == 0
    ups_m = sp.simplify(dR0_dm * m / R0)
    assert sp.simplify(ups_m + m / (1 - m)) == 0
    ups_beta = sp.simplify(sp.diff(R0, beta) * beta / R0)
    assert ups_beta == 1

    # 3. Corrected Theorem 3.3 Routh-Hurwitz factorization at b = 1
    J_inf = F - V
    lam = sp.Symbol("lam")
    poly = sp.Poly(sp.expand((lam * sp.eye(3) - J_inf).det()), lam)
    a1, a2, a3 = poly.all_coeffs()[1:]
    assert sp.simplify(a3 - k1 * k2 * k3 * (1 - R0)) == 0

    C1 = (1 - c) * (1 - m) * beta
    C2 = c * (1 - m) * beta
    g1 = (1 - p) * gamma
    D2 = k2 - C2
    X = k1 * D2 - alpha * C1
    Y = k3 * D2 - g1 * omega * C2
    rh_id = (
        (k1 + k3) * (k1 * k3)
        + 2 * k1 * k3 * D2
        + (k1 + D2) * X
        + (k3 + D2) * Y
        + g1 * omega * alpha * C1
    )
    assert sp.simplify((a1 * a2 - a3) - rh_id) == 0

    # 4. Baseline Table 4 numerical witness
    t4 = {
        Lam: sp.Rational(250), beta: sp.Rational(7, 100), rho: sp.Rational(5, 100),
        gamma: sp.Rational(287, 1000), p: sp.Rational(129, 1000),
        theta: sp.Rational(1106456, 10000000), d: sp.Rational(1, 10),
        d1: sp.Rational(575, 10000), mu: sp.Rational(142, 10000),
        delta: sp.Rational(3, 10), phi: sp.Rational(1630), m: sp.Rational(1, 2),
        b: sp.Rational(1, 4), c: sp.Rational(1, 4), omega: sp.Rational(3, 4),
        alpha: sp.Rational(129, 1000),
    }
    w_fI_err = sp.simplify(fI_at_dfep.subs(t4))
    w_R0 = float(R0.subs(t4))
    w_ups_m = sp.simplify(ups_m.subs(t4))
    assert w_fI_err == sp.Rational(2445, 2)
    assert w_ups_m == -1
    assert 0 < w_R0 < 1

    payload = {
        "problem_id": "mathematical-drug-resistance-tb-dynamics-4159802526270z",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "dfep_nonexistence_erratum_audit",
                "fI_at_claimed_DFEP": str(fI_at_dfep),
                "table4_baseline_fI_residual": float(w_fI_err),
                "necessary_and_sufficient_condition": "(1 - b) * phi = 0",
                "ok": True,
            },
            {
                "name": "next_generation_R0_and_media_sensitivity",
                "FVinv_rank": 1,
                "table4_baseline_R0": round(w_R0, 6),
                "normalized_media_sensitivity_index": str(ups_m),
                "table4_media_sensitivity_value": int(w_ups_m),
                "ok": True,
            },
            {
                "name": "corrected_b1_routh_hurwitz_identity",
                "a3_identity": "k1 * k2 * k3 * (1 - R0)",
                "a1_a2_minus_a3_sum_of_positives": True,
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
