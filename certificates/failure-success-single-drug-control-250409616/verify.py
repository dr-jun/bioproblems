#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Failure and Success in Single-Drug Control of Antimicrobial Resistance
Problem ID: failure-success-single-drug-control-250409616
Source: Anderson A, Katz R, Calà Campana F, Giordano G (2025),
        Failure and Success in Single-Drug Control of Antimicrobial Resistance,
        IEEE Control Systems Letters (DOI 10.1109/LCSYS.2025.3576308) / arXiv:2504.09616.
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    alpha, beta, N, K, delta, uM, umax, Emax, EC50, mu = sp.symbols(
        "alpha beta N K delta uM umax Emax EC50 mu", positive=True
    )
    b, s, u, l = sp.symbols("b s u l", positive=True)
    k = sp.Symbol("k", integer=True, positive=True)

    # 1. Proposition 1: Viable periodic impulsive therapy
    w = l * uM
    dtau = sp.log(l + 1) / delta
    u_end = sp.simplify((w + uM) * sp.exp(-delta * dtau))
    assert sp.simplify(u_end - uM) == 0

    # 2. Proposition 2: Immune-only dynamics factorization, discriminant & Vieta identities
    q = N / K
    n = beta / alpha
    D_disc = (q - 1)**2 - 4 * q * (n - 1)
    I_b = beta * K / (K + b)
    bdot_imm = alpha * b * (1 - b / N) - I_b * b
    quad = -b**2 + K * (q - 1) * b - K * N * (n - 1)
    assert sp.simplify(bdot_imm - (alpha * b / (N * (K + b))) * quad) == 0

    b1 = K * ((q - 1) - sp.sqrt(D_disc)) / 2
    b2 = K * ((q - 1) + sp.sqrt(D_disc)) / 2
    assert sp.simplify(b1 + b2 - K * (q - 1)) == 0
    assert sp.simplify(b1 * b2 - K * N * (n - 1)) == 0
    assert sp.simplify(bdot_imm.subs(b, b1)) == 0
    assert sp.simplify(bdot_imm.subs(b, b2)) == 0

    # Fig. 1 concrete biological parameters (N=1e8, K=1e4, alpha=0.88, beta=100)
    fig1 = {N: sp.Integer(10**8), K: sp.Integer(10**4), alpha: sp.Rational(88, 100), beta: sp.Integer(100)}
    D_fig1 = sp.simplify(D_disc.subs(fig1))
    b1_fig1 = float(b1.subs(fig1).evalf())
    b2_fig1 = float(b2.subs(fig1).evalf())
    assert D_fig1 > 0
    assert 0 < b1_fig1 < b2_fig1 < 1e8

    # 3. Hill PD monotonicity & domain D boundary invariance
    D_hill = Emax * (u / EC50)**k / (1 + (u / EC50)**k)
    assert sp.simplify(D_hill.subs(u, EC50) - Emax / 2) == 0
    dD_du = sp.simplify(sp.diff(D_hill, u))
    assert sp.simplify(dD_du - Emax * k * (u / EC50)**k / (u * (1 + (u / EC50)**k)**2)) == 0

    bdot = bdot_imm - D_hill * s
    sdot = alpha * s * (1 - b / N) - I_b * s - D_hill * s - mu * s
    assert sp.simplify(sdot.subs(s, 0)) == 0
    assert sp.simplify((sdot - bdot).subs(s, b) - (-mu * b)) == 0

    # Derivative of bdot_imm at equilibria (local stability check: b0=0, b1 unstable, b2 stable)
    dbdot_imm = sp.diff(bdot_imm, b)
    assert sp.simplify(dbdot_imm.subs(b, 0) - (alpha - beta)) == 0  # < 0 since beta > alpha
    assert float(dbdot_imm.subs({**fig1, b: b1_fig1}).evalf()) > 0
    assert float(dbdot_imm.subs({**fig1, b: b2_fig1}).evalf()) < 0

    payload = {
        "problem_id": "failure-success-single-drug-control-250409616",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "proposition1_impulsive_pk_viability",
                "period_formula": "log(l + 1)/delta",
                "endpoint_u_dtau": str(u_end),
                "ok": True,
            },
            {
                "name": "proposition2_immune_equilibria_trichotomy_and_fig1_witness",
                "vieta_sum": "K*(q - 1)",
                "vieta_prod": "K*N*(n - 1)",
                "fig1_b1_unstable": round(b1_fig1, 2),
                "fig1_b2_stable": round(b2_fig1, 2),
                "ok": True,
            },
            {
                "name": "hill_pd_monotonicity_and_domain_invariance",
                "D_at_EC50": "Emax/2",
                "diagonal_flux_sdot_minus_bdot": "-mu*b",
                "dbdot_at_0": "alpha - beta < 0",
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
