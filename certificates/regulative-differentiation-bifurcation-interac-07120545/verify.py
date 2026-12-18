#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Nakajima & Kaneko (2007) Regulative Stem-Cell Differentiation Bifurcation
Problem ID: regulative-differentiation-bifurcation-interac-07120545
Source: Nakajima A, Kaneko K (2007), arXiv:0712.0545 (q-bio.CB).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Benchmark single-cell bistability (Eq. 1: K_u=0.1, A_u=0.04, tau=10, v=0.4)
    u = sp.Symbol("u", real=True)
    Ku, Au, tau, v_bench = sp.Rational(1, 10), sp.Rational(1, 25), sp.Integer(10), sp.Rational(2, 5)
    f_bench = (u**2 / (Ku**2 + v_bench**2 + u**2) - u + Au) / tau
    vals = [float(f_bench.subs(u, x)) for x in [sp.Rational(1, 20), sp.Rational(1, 10), sp.Rational(1, 2), sp.Rational(9, 10)]]
    assert vals[0] > 0 and vals[1] < 0 and vals[2] > 0 and vals[3] < 0

    # 2. Model II exact N1 = -A*N + B and simplified A(v)
    c2, u1b, u2b, Kvb, N, N1, v = sp.symbols("c2 u1b u2b Kvb N N1 v", positive=True)
    h1 = u1b / (Kvb + u1b)
    h2 = u2b / (Kvb + u2b)
    A_m2 = sp.simplify(h2 / (h1 - h2))
    A_m2_text = sp.simplify((u2b / Kvb + u2b / u1b) / (1 - u2b / u1b))
    assert sp.simplify(A_m2 - A_m2_text) == 0
    B_m2 = v / (c2 * (h1 - h2))
    sig_m2 = c2 * (N1 * h1 + (N - N1) * h2)
    assert sp.simplify(sig_m2.subs(N1, -A_m2 * N + B_m2) - v) == 0

    # 3. Model III exact N1/N = A_tilde + B_tilde/N and beta -> infinity limit
    cv1, cv2 = sp.symbols("cv1 cv2", positive=True)
    A_t = 1 / (1 + ((cv1 * u1b - cv2 * Kvb * v) / (cv2 * Kvb * v - cv1 * u2b)) * ((Kvb + u2b) / (Kvb + u1b)))
    B_t = v / (cv1 * (h1 - h2) + cv2 * Kvb * v * (1 / (Kvb + u2b) - 1 / (Kvb + u1b)))
    g3 = cv1 * (N1 * h1 + (N - N1) * h2) - cv2 * v * (N1 * (1 - h1) + (N - N1) * (1 - h2)) - v
    assert sp.simplify(g3.subs(N1, N * (A_t + B_t / N))) == 0
    # Infinite-Hill limit (u2 < Kv < u1 => u2b/Kvb -> 0, Kvb/u1b -> 0)
    eps1, eps2 = sp.symbols("eps1 eps2", positive=True)
    A_t_scaled = sp.simplify(A_t.subs(u2b, eps2 * Kvb).subs(Kvb, eps1 * u1b))
    A_inf = sp.simplify(A_t_scaled.subs({eps1: 0, eps2: 0}))
    assert sp.simplify(A_inf - v / (cv1 / cv2 + v)) == 0

    # 4. Furusawa-Kaneko medium nutrient balance (Eq. 22)
    Denv, D, V, S, xbar, X = sp.symbols("Denv D V S xbar X", positive=True)
    X_sol = (xbar + (V * Denv / D) * (S / N)) / (1 + (V * Denv / D) * (1 / N))
    assert sp.simplify(Denv * (S - X_sol) - (D / V) * N * (X_sol - xbar)) == 0
    assert sp.simplify((X_sol - xbar) - (S - xbar) / (1 + (D / (V * Denv)) * N)) == 0

    payload = {
        "problem_id": "regulative-differentiation-bifurcation-interac-07120545",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "single_cell_feedback_bistability_sign_changes",
                "benchmark_f_values": [round(x, 6) for x in vals],
                "ok": True,
            },
            {
                "name": "model_ii_size_regulation_slope_identity",
                "A_simplified": "((u2/Kv)^beta + (u2/u1)^beta) / (1 - (u2/u1)^beta)",
                "ok": True,
            },
            {
                "name": "model_iii_proportion_preservation_and_beta_inf_limit",
                "A_inf": "v / (cv1/cv2 + v)",
                "ok": True,
            },
            {
                "name": "fk_medium_nutrient_convex_combination_and_decay",
                "distance_to_cluster_mean": "|S - xbar| / (1 + (D/(V*Denv))*N)",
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
