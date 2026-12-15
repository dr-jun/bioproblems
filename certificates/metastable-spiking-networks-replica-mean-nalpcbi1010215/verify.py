#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Metastable Spiking Networks in the Replica-Mean-Field Limit
Problem ID: metastable-spiking-networks-replica-mean-nalpcbi1010215
Source: Yu L, Taillefumier TO (2022), Metastable spiking networks in the replica-mean-field limit,
        PLoS Computational Biology 18(6):e1010215 (PMC9246178, PMID:35714155).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Linear Hawkes RMF rate & variance (Eqs. 3 & 5)
    h, tau, mu, K = sp.symbols("h tau mu K", positive=True)
    beta_star = h / (1 - tau * (K - 1) * mu)
    assert sp.simplify(h + tau * (K - 1) * mu * beta_star - beta_star) == 0
    dbeta_dmu = sp.simplify(sp.diff(beta_star, mu))
    assert sp.simplify(dbeta_dmu - tau * (K - 1) * h / (1 - tau * (K - 1) * mu) ** 2) == 0
    var_lam = (tau / 2) * (K - 1) * mu ** 2 * beta_star
    # Witness: K=10, tau=1/10, h=1/10, mu=1/2
    w_subs = {K: 10, tau: sp.Rational(1, 10), h: sp.Rational(1, 10), mu: sp.Rational(1, 2)}
    w_beta = sp.simplify(beta_star.subs(w_subs))
    w_var = sp.simplify(var_lam.subs(w_subs))
    assert w_beta == sp.Rational(2, 11)
    assert w_var == sp.Rational(9, 440)

    # 2. LER MGF Eq. (13) missing-h erratum & Eq. (14) zero-baseline ODE
    a, u, x = sp.symbols("a u x", real=True)
    lam_expr = h * sp.exp(a * x)
    assert sp.simplify(lam_expr * sp.exp(u * x) - h * sp.exp((u + a) * x)) == 0
    # Printed Eq. (13) equals true value iff h == 1
    assert sp.solve(sp.Eq(h * sp.exp((u + a) * x), sp.exp((u + a) * x)), h) == [1]

    V = sp.Function("V")
    q = sp.Function("q")
    q0 = sp.Symbol("q0", nonzero=True)
    L = q(u) / q0
    res_h0 = sp.simplify(sp.diff(L, u) / tau - (V(u) / u) * L)
    res_h0_sub = sp.simplify(res_h0.subs(sp.diff(q(u), u), (tau * V(u) / u) * q(u)))
    assert res_h0_sub == 0

    # 3. Low-baseline Lambert-W saddle-node bifurcation (Eq. 22) & contrast Delta (Eq. 24)
    w, beta = sp.symbols("w beta", positive=True)
    g = beta * sp.exp(-w * beta)
    dg = sp.simplify(sp.diff(g, beta))
    assert sp.simplify(dg - (1 - w * beta) * sp.exp(-w * beta)) == 0
    crit_beta = sp.solve(sp.Eq(dg, 0), beta)[0]
    assert crit_beta == 1 / w
    h_c = sp.simplify(g.subs(beta, crit_beta))
    assert sp.simplify(h_c - 1 / (sp.E * w)) == 0
    assert sp.limit(g, beta, sp.oo) == 0

    # Bistable numerical witness: w=1, h=1/5 < 1/e
    b_down = float(-sp.LambertW(-sp.Rational(1, 5), 0))
    b_up = float(-sp.LambertW(-sp.Rational(1, 5), -1))
    assert 0 < b_down < 1.0 < b_up
    assert abs(b_down - 0.2 * float(sp.exp(b_down))) < 1e-12
    assert abs(b_up - 0.2 * float(sp.exp(b_up))) < 1e-12

    bEu, bIu, bEd, bId, c = sp.symbols("bEu bIu bEd bId c", positive=True)
    Delta = ((bEu + bIu) - (bEd + bId)) / ((bEu + bIu) + (bEd + bId))
    assert sp.simplify(Delta.subs({bEu: c * bEu, bIu: c * bIu, bEd: c * bEd, bId: c * bId}) - Delta) == 0

    payload = {
        "problem_id": "metastable-spiking-networks-replica-mean-nalpcbi1010215",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "linear_hawkes_rmf_rate_and_variance",
                "beta_star_witness": str(w_beta),
                "variance_witness": str(w_var),
                "dbeta_dmu": str(dbeta_dmu),
                "ok": True,
            },
            {
                "name": "ler_mgf_eq13_erratum_and_h0_ode",
                "eq13_missing_factor": "h_i (matches only for h_i = 1)",
                "h0_ode_residual": "0",
                "ok": True,
            },
            {
                "name": "lambert_w_saddle_node_metastability_and_contrast",
                "h_c": str(h_c),
                "b_down_witness": round(b_down, 8),
                "b_up_witness": round(b_up, 8),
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
