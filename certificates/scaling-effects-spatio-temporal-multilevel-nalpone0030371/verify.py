#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: FHN Fast-Slow Fold Bifurcation & Variance Scaling in Epileptic Seizures
Problem ID: scaling-effects-spatio-temporal-multilevel-nalpone0030371
Source: Meisel C, Kuehn C (2012), Scaling Effects and Spatio-Temporal Multilevel Dynamics in
        Epileptic Seizures, PLoS ONE 7(2):e30371 (PMC3281841, PMID:22363431).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    x, y, u = sp.symbols("x y u", real=True)
    eps, gam, b, sig = sp.symbols("epsilon gamma b sigma", positive=True)

    # 1. Critical manifold c0(x) = x - x^3, exact fold points & page-2 typo refutation
    c0 = x - x ** 3
    dc0 = sp.diff(c0, x)
    assert sp.simplify(dc0 - (1 - 3 * x ** 2)) == 0
    folds = sorted(sp.solve(dc0, x), key=lambda v: float(v))
    x_neg, x_pos = -1 / sp.sqrt(3), 1 / sp.sqrt(3)
    assert folds == [x_neg, x_pos]
    y_neg = sp.simplify(c0.subs(x, x_neg))
    y_pos = sp.simplify(c0.subs(x, x_pos))
    assert sp.simplify(y_pos - 2 / (3 * sp.sqrt(3))) == 0
    assert sp.simplify(y_neg + 2 / (3 * sp.sqrt(3))) == 0

    # Refute printed page-2 typo (± x^{-1/3}): x=1 gives c0'(1)=-2!=0, x=3^{-1/3} gives c0' = 1 - 3^{1/3} < 0
    typo_fixed = dc0.subs(x, 1)
    typo_num = sp.simplify(dc0.subs(x, sp.Integer(3) ** (-sp.Rational(1, 3))))
    assert typo_fixed == -2
    assert float(typo_num) < 0

    # 2. Global equilibrium cubic q(x) = x^3 + (gamma - 1) x + b, regime boundary & 2D FHN Jacobian
    q = x ** 3 + (gam - 1) * x + b
    b_fold = (3 * gam - 2) / (3 * sp.sqrt(3))
    assert sp.simplify(q.subs(x, x_pos) - (b_fold + b)) == 0
    assert sp.simplify(q.subs(x, x_neg) - (b - b_fold)) == 0

    # 2D FHN Jacobian for dx/dt = (x - x^3 - y)/eps, dy/dt = gam*x - y + b
    f1 = (x - x ** 3 - y) / eps
    f2 = gam * x - y + b
    J = sp.Matrix([f1, f2]).jacobian([x, y])
    trJ = sp.simplify(J.trace())
    detJ = sp.simplify(J.det())
    assert sp.simplify(trJ - ((1 - 3 * x ** 2) / eps - 1)) == 0
    assert sp.simplify(detJ - ((gam - 1 + 3 * x ** 2) / eps)) == 0
    hopf_x2 = sp.solve(trJ, x ** 2)[0]
    assert sp.simplify(hopf_x2 - (1 - eps) / 3) == 0

    # Fig. 1 exact parameters: eps = 0.005, gam = 2, b = 0 (oscillatory) vs b = 0.8 (excitable)
    b_fold_fig1 = b_fold.subs(gam, 2)
    assert float(b_fold_fig1) < 0.8
    assert float(trJ.subs({eps: sp.Rational(5, 1000), x: 0})) > 0

    # 3. Exact fold Taylor expansion & inverse-sqrt OU variance scaling limit (Eq. 4)
    u_pos = sp.Symbol("u_pos", positive=True)
    y_diff = sp.simplify(c0.subs(x, x_neg - u_pos) - y_neg)
    assert sp.simplify(y_diff - u_pos ** 2 * (sp.sqrt(3) + u_pos)) == 0
    restoring = sp.simplify(3 * (x_neg - u_pos) ** 2 - 1)
    assert sp.simplify(restoring - u_pos * (2 * sp.sqrt(3) + 3 * u_pos)) == 0

    V_ou = (sig ** 2 / (2 * eps ** 2)) / restoring
    scaled = sp.simplify(sp.sqrt(y_diff) * V_ou)
    prefactor = sig ** 2 / (4 * sp.root(3, 4) * eps ** 2)
    lim_val = sp.simplify(sp.limit(scaled, u_pos, 0, "+"))
    assert sp.simplify(lim_val - prefactor) == 0

    payload = {
        "problem_id": "scaling-effects-spatio-temporal-multilevel-nalpone0030371",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "critical_manifold_folds_and_page2_typo_refutation",
                "exact_folds": ["-sqrt(3)/3", "sqrt(3)/3"],
                "fold_ordinates": ["-2*sqrt(3)/9", "2*sqrt(3)/9"],
                "printed_typo_x1_deriv": int(typo_fixed),
                "printed_typo_3_neg_third_deriv": round(float(typo_num), 6),
                "ok": True,
            },
            {
                "name": "regime_boundary_and_2d_fhn_hopf_jacobian",
                "b_fold_formula": "(3*gamma - 2)/(3*sqrt(3))",
                "fig1_b_fold_gamma2": round(float(b_fold_fig1), 6),
                "hopf_x_sq": "(1 - epsilon)/3",
                "ok": True,
            },
            {
                "name": "fold_inverse_sqrt_ou_variance_scaling",
                "y_minus_yfold_factorization": "u^2*(sqrt(3) + u)",
                "restoring_rate_factorization": "u*(2*sqrt(3) + 3*u)",
                "asymptotic_prefactor_A": "sigma^2/(4*3^(1/4)*epsilon^2)",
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
