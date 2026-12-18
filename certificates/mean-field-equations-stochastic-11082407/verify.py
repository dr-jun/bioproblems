#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Stochastic Delayed Firing-Rate Neural Field Mean-Field Equations
Problem ID: mean-field-equations-stochastic-11082407
Source: Jonathan Touboul (2011/2012), arXiv:1108.2407, Physica D 241(15):1223-1244.
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    theta, J, g, s, k, N, Lam, tau, v_init, t, x, y = sp.symbols(
        "theta J g s k N Lam tau v_init t x y", positive=True
    )

    # 1. One-layer non-delayed pitchfork ellipse (Sec. 3.1, line 340)
    v0 = (theta / 2) * N
    Fp0_sq = g**2 / (2 * sp.pi * (1 + g**2 * v0))
    N_pf = sp.solve(sp.Eq(J**2 * Fp0_sq, 1 / theta**2), N)[0]
    N_pf_paper = (J**2 * theta**2 * g**2 / (2 * sp.pi) - 1) * (2 / (theta * g**2))
    assert sp.simplify(N_pf - N_pf_paper) == 0

    # 2. One-layer Turing-Hopf threshold audit (Sec. 3.1, line 383): missing factor 2/theta
    C_k = (1 - sp.exp(-1 / s)) ** 2 / (1 / s**2 + 4 * sp.pi**2 * k**2)
    Lam_true = sp.solve(sp.Eq(Fp0_sq * C_k, 1 / theta**2), N)[0]
    Lam_true_formula = (theta / sp.pi) * C_k - 2 / (theta * g**2)
    Lam_printed = (theta**2 / (2 * sp.pi)) * C_k - 1 / g**2
    assert sp.simplify(Lam_true - Lam_true_formula) == 0
    assert sp.simplify(Lam_true_formula - (2 / theta) * Lam_printed) == 0

    # Concrete counterexample witnesses at theta=1 (false negative) and theta=4 (false positive)
    Lam_p1 = float(Lam_printed.subs({theta: 1, g: 10, s: 1, k: 0}).evalf())
    Lam_t1 = float(Lam_true_formula.subs({theta: 1, g: 10, s: 1, k: 0}).evalf())
    assert Lam_p1 > 0 and abs(Lam_t1 - 2 * Lam_p1) < 1e-12
    N1 = 1.5 * Lam_p1
    assert N1 > Lam_p1 and N1 < Lam_t1

    Lam_p4 = float(Lam_printed.subs({theta: 4, g: 10, s: 1, k: 0}).evalf())
    Lam_t4 = float(Lam_true_formula.subs({theta: 4, g: 10, s: 1, k: 0}).evalf())
    assert Lam_p4 > 0 and abs(Lam_t4 - 0.5 * Lam_p4) < 1e-12
    N4 = 0.75 * Lam_p4
    assert N4 < Lam_p4 and N4 > Lam_t4

    # 3. Network I Hopf cascade & Lambert-W asymptotics audit (Sec. 3.2.1, lines 492-521)
    zeta, F0p = sp.symbols("zeta F0p")
    W_net1 = sp.Matrix([[1, -1], [1, 1]])
    assert W_net1 * sp.Matrix([sp.Rational(1, 2), sp.Rational(1, 2)]) + sp.Matrix([0, -1]) == sp.Matrix([0, 0])
    A_mat = -(zeta + 1) * sp.eye(2) + F0p * sp.exp(-zeta * tau) * W_net1
    det_A = sp.simplify(A_mat.det())
    det_fact = (-(zeta + 1) + F0p * sp.exp(-zeta * tau) * (1 + sp.I)) * (
        -(zeta + 1) + F0p * sp.exp(-zeta * tau) * (1 - sp.I)
    )
    assert sp.simplify(det_A - det_fact) == 0

    Fp0_net1 = g / sp.sqrt(2 * sp.pi * (1 + g**2 * Lam**2 / 2))
    omega_sq = sp.simplify(2 * Fp0_net1**2 - 1)
    Lam_star_sq = sp.solve(sp.Eq(omega_sq, 0), Lam**2)[0]
    assert sp.simplify(Lam_star_sq - 2 * (1 / sp.pi - 1 / g**2)) == 0

    # Lambert-W argument modulus limits (line 505 audit)
    z_mod = sp.simplify(Fp0_net1 * tau * sp.exp(tau) * sp.sqrt(2))
    assert sp.limit(z_mod, Lam, sp.oo) == 0
    assert sp.limit(z_mod, tau, sp.oo) == sp.oo

    # 4. Variance ODE, Remark after Thm 2 covariance audit (lines 287-290), and line 346 probit-vs-erf audit
    v_true = sp.exp(-2 * t / theta) * v_init + (theta * Lam**2 / 2) * (1 - sp.exp(-2 * t / theta))
    assert sp.simplify(sp.diff(v_true, t) - (-(2 / theta) * v_true + Lam**2)) == 0
    assert sp.limit(v_true, t, sp.oo) == theta * Lam**2 / 2

    c_printed = sp.exp(-2 * t / theta) * v_init + (theta * Lam**2 / 2) * (sp.exp(2 * t / theta) - 1)
    diff_cov = sp.simplify(c_printed - v_true)
    expected_diff = (theta * Lam**2 / 2) * (sp.exp(t / theta) - sp.exp(-t / theta)) ** 2
    assert sp.simplify(diff_cov - expected_diff) == 0
    assert sp.limit(c_printed, t, sp.oo) == sp.oo

    # Line 346 probit vs standard-erf y-derivative audit
    u_expr = g * x / sp.sqrt(1 + g**2 * y)
    Phi_prime = sp.exp(-(u_expr**2) / 2) / sp.sqrt(2 * sp.pi)
    probit_dy = sp.simplify(Phi_prime * sp.diff(u_expr, y))
    probit_dy_formula = -(g**3 * x) / (2 * sp.sqrt(2 * sp.pi * (1 + g**2 * y) ** 3)) * sp.exp(
        -(g**2 * x**2) / (2 * (1 + g**2 * y))
    )
    printed_dy = -(g**3 * x) / sp.sqrt(sp.pi * (1 + g**2 * y) ** 3) * sp.exp(
        -(g**2 * x**2) / (1 + g**2 * y)
    )
    assert sp.simplify(probit_dy - probit_dy_formula) == 0
    # Ratio equals 1 iff u^2 = 3*log(2)
    ratio_dy = sp.simplify(probit_dy_formula / printed_dy)
    assert sp.simplify(ratio_dy - sp.exp(g**2 * x**2 / (2 * (1 + g**2 * y))) / (2 * sp.sqrt(2))) == 0
    diff_dy_ex = float(sp.Abs(probit_dy_formula - printed_dy).subs({g: 1, x: 1, y: 0}).evalf())
    assert diff_dy_ex > 0.08

    payload = {
        "problem_id": "mean-field-equations-stochastic-11082407",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "one_layer_pitchfork_ellipse_exact",
                "threshold": "(J^2 * theta^2 * g^2 / (2*pi) - 1) * (2 / (theta * g^2))",
                "ok": True,
            },
            {
                "name": "line_383_turing_hopf_threshold_missing_2_over_theta_audit",
                "true_threshold": "(theta / pi) * C_k(s) - 2 / (theta * g^2)",
                "printed_threshold": "(theta^2 / (2*pi)) * C_k(s) - 1 / g^2",
                "ratio_true_over_printed": "2 / theta",
                "theta1_false_negative_witness": {
                    "Lam_printed": round(Lam_p1, 6),
                    "Lam_true": round(Lam_t1, 6),
                    "N_witness": round(N1, 6),
                },
                "theta4_false_positive_witness": {
                    "Lam_printed": round(Lam_p4, 6),
                    "Lam_true": round(Lam_t4, 6),
                    "N_witness": round(N4, 6),
                },
                "ok": True,
            },
            {
                "name": "network1_hopf_cascade_and_line_505_lambert_limit_audit",
                "lambda_star_sq": "2 * (1/pi - 1/g^2)",
                "lambert_mod_limit_Lam_inf": "0",
                "lambert_mod_limit_tau_inf": "+oo (refutes line 505 claim of -> 0)",
                "ok": True,
            },
            {
                "name": "variance_ode_thm2_covariance_blowup_and_line_346_probit_audit",
                "covariance_discrepancy": "(theta * Lam^2 / 2) * (exp(t/theta) - exp(-t/theta))^2 > 0",
                "probit_vs_printed_dy_coincidence": "x = 0 or g^2 x^2 / (1 + g^2 y) = 3 * log(2)",
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(
        json.dumps(payload, indent=2) + "\n", encoding="utf-8"
    )
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
