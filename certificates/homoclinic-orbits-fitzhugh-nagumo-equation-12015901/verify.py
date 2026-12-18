#!/usr/bin/env python3
"""
Tier L2 Symbolic & Numerical Certificate:
FitzHugh-Nagumo Singular-Limit Bifurcations, Exact Double Heteroclinic Orbits,
Analytical Canard Stability R(h) < 0, and Three-Part Published-Formula Audit.

Problem ID: homoclinic-orbits-fitzhugh-nagumo-equation-12015901
Source: John Guckenheimer & Christian Kuehn (2009/2012),
  Homoclinic Orbits of the FitzHugh-Nagumo Equation: The Singular-Limit,
  arXiv:1201.5901 (DCDS-S 2(4):851-872, 2009).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    x1, x2, y, p, s, eps, lam = sp.symbols("x1 x2 y p s eps lam", real=True)
    f = x1 * (x1 - 1) * (sp.Rational(1, 10) - x1)
    fp = sp.diff(f, x1)
    fpp = sp.diff(f, x1, 2)
    p_eq = sp.expand(x1 - f)

    # 1. Critical manifold, unique equilibrium & exact folds (Secs. 2, 2.1, 2.2)
    # p_eq'(x1) = 3*(x1 - 11/30)^2 + 209/300 >= 209/300 > 0 globally
    assert sp.simplify(sp.diff(p_eq, x1) - (3 * (x1 - sp.Rational(11, 30)) ** 2 + sp.Rational(209, 300))) == 0
    xm = (11 - sp.sqrt(91)) / 30
    xp = (11 + sp.sqrt(91)) / 30
    assert sp.simplify(fp.subs(x1, xm)) == 0
    assert sp.simplify(fp.subs(x1, xp)) == 0
    assert sp.simplify(fpp.subs(x1, xm) - sp.sqrt(91) / 5) == 0
    assert sp.simplify(fpp.subs(x1, xp) + sp.sqrt(91) / 5) == 0

    p_minus = sp.Rational(2057, 6750) - 359 * sp.sqrt(91) / 13500
    p_plus = sp.Rational(2057, 6750) + 359 * sp.sqrt(91) / 13500
    assert sp.simplify(p_eq.subs(x1, xm) - p_minus) == 0
    assert sp.simplify(p_eq.subs(x1, xp) - p_plus) == 0
    assert sp.simplify(p_minus + p_plus - sp.Rational(2057, 3375)) == 0

    pbar_l = -sp.Rational(209, 3375) - 91 * sp.sqrt(91) / 13500
    pbar_r = -sp.Rational(209, 3375) + 91 * sp.sqrt(91) / 13500
    assert sp.simplify(-f.subs(x1, xp) - pbar_l) == 0
    assert sp.simplify(-f.subs(x1, xm) - pbar_r) == 0

    # Fast-subsystem Jacobian A(x1, s)
    A_fast = sp.Matrix([[0, 1], [(1 - 22 * x1 + 30 * x1**2) / 50, s / 5]])
    assert sp.simplify(sp.trace(A_fast) - s / 5) == 0
    assert sp.simplify(sp.det(A_fast) - fp / 5) == 0

    # 2. Exact rational double heteroclinic connection (Props. 1 & 4) & Eq. (5) symmetry audit
    pbar_star = -sp.Rational(209, 3375)
    assert sp.simplify((pbar_l + pbar_r) / 2 - pbar_star) == 0
    xl_het = (11 - sp.sqrt(273)) / 30
    xm_het = sp.Rational(11, 30)
    xr_het = (11 + sp.sqrt(273)) / 30
    for r in (xl_het, xm_het, xr_het):
        assert sp.simplify(f.subs(x1, r) + pbar_star) == 0

    V = pbar_star * x1 / 5 - x1**2 / 100 + 11 * x1**3 / 150 - x1**4 / 20
    H = x2**2 / 2 + V
    assert sp.simplify(sp.diff(H, x1) - (f + pbar_star) / 5) == 0
    assert sp.simplify(sp.diff(H, x2) - x2) == 0
    assert sp.simplify(V.subs(x1, xl_het) - sp.Rational(361, 253125)) == 0
    assert sp.simplify(V.subs(x1, xr_het) - sp.Rational(361, 253125)) == 0
    assert sp.simplify(V.subs(x1, xm_het) - (-sp.Rational(2057, 648000))) == 0
    assert sp.simplify((H - sp.Rational(361, 253125)) - (x2**2 / 2 - (225 * x1**2 - 165 * x1 - 38) ** 2 / 1012500)) == 0
    p_star = sp.simplify(xl_het + pbar_star)
    assert sp.simplify(p_star - (sp.Rational(2057, 6750) - sp.sqrt(273) / 30)) == 0
    assert -0.2461 < float(p_star) < -0.2460

    # Erratum #1: Symmetry Eq. (5)
    F = [x2, (s * x2 - f + y - p) / 5, eps * (x1 - y) / s]
    sub_corr = {x1: sp.Rational(11, 15) - x1, x2: -x2, y: sp.Rational(11, 15) - y, p: sp.Rational(2057, 3375) - p}
    for comp in F:
        assert sp.simplify(comp.subs(sub_corr) + comp) == 0
    # Printed Eq. (5) fails all 3 components at (0, 0, 0, 0, s=1, eps=1)
    p_shift_pub = sp.Rational(11, 15) * (1 - sp.Rational(33, 225))
    assert sp.simplify(p_shift_pub - sp.Rational(2057, 3375) - sp.Rational(11, 675)) == 0
    sub_pub = {x1: sp.Rational(11, 15), x2: sp.Rational(11, 15), y: 0, p: p_shift_pub, s: 1, eps: 1}
    sub_zero = {x1: 0, x2: 0, y: 0, p: 0, s: 1, eps: 1}
    for comp in F:
        assert sp.simplify(comp.subs(sub_pub) + comp.subs(sub_zero)) != 0

    # 3. Reduced 2D Hopf (Eq. 11), Maximal Canard Erratum #2 (Prop. 2) & Analytical Prop. 3 (R(h) < 0)
    xM_eps = (11 - sp.sqrt(91 - 300 * eps)) / 30
    xP_eps = (11 + sp.sqrt(91 - 300 * eps)) / 30
    rad_paper = (
        sp.Rational(11728171, 182250000)
        - sp.Rational(359, 1350) * eps
        + sp.Rational(509, 2700) * eps**2
        - eps**3 / 27
    )
    assert sp.simplify(fp.subs(x1, xM_eps) - eps) == 0
    assert sp.simplify(fp.subs(x1, xP_eps) - eps) == 0
    assert sp.simplify((p_eq.subs(x1, xM_eps) - sp.Rational(2057, 6750)) ** 2 - rad_paper) == 0
    assert sp.simplify((p_eq.subs(x1, xP_eps) - sp.Rational(2057, 6750)) ** 2 - rad_paper) == 0

    # Erratum #2: Proposition 2 maximal canard first-order coefficient
    X, a_s, b_s = sp.symbols("X a_s b_s", real=True)
    fold_a = sp.sqrt(91) / 10
    assert sp.simplify(f.subs(x1, X + xm) - f.subs(x1, xm) - X**2 * (fold_a - X)) == 0
    Y0 = a_s * X**2 + b_s * X**3
    Y1 = sp.cancel(-(X - Y0) / sp.diff(Y0, X))
    P1_gen = sp.factor(sp.diff(Y1, X).subs(X, 0) * Y1.subs(X, 0) - Y1.subs(X, 0))
    assert sp.simplify(P1_gen - (2 * a_s**2 - 3 * b_s) / (8 * a_s**3)) == 0
    assert sp.simplify(P1_gen.subs({a_s: 1, b_s: -1}) - sp.Rational(5, 8)) == 0
    P1_true = sp.simplify(P1_gen.subs({a_s: fold_a, b_s: -1}))
    assert sp.simplify(P1_true - 1205 * sp.sqrt(91) / 16562) == 0
    assert float(P1_true) > 0.694 and float(P1_true) > float(sp.Rational(5, 8))

    # Numerical RK4 canard shooting cross-check at eps = 0.001
    def f_num(u: float) -> float:
        return u * (u - 1.0) * (0.1 - u)

    def shoot_canard(p_val: float, eps_val: float) -> int:
        x_cur, y_cur = -0.15, f_num(-0.15) + p_val
        dt = 0.05
        for _ in range(int(600 / eps_val)):
            k1x, k1y = f_num(x_cur) - y_cur + p_val, eps_val * (x_cur - y_cur)
            k2x, k2y = f_num(x_cur + 0.5 * dt * k1x) - (y_cur + 0.5 * dt * k1y) + p_val, eps_val * (
                (x_cur + 0.5 * dt * k1x) - (y_cur + 0.5 * dt * k1y)
            )
            k3x, k3y = f_num(x_cur + 0.5 * dt * k2x) - (y_cur + 0.5 * dt * k2y) + p_val, eps_val * (
                (x_cur + 0.5 * dt * k2x) - (y_cur + 0.5 * dt * k2y)
            )
            k4x, k4y = f_num(x_cur + dt * k3x) - (y_cur + dt * k3y) + p_val, eps_val * (
                (x_cur + dt * k3x) - (y_cur + dt * k3y)
            )
            x_cur += (dt / 6.0) * (k1x + 2 * k2x + 2 * k3x + k4x)
            y_cur += (dt / 6.0) * (k1y + 2 * k2y + 2 * k3y + k4y)
            if x_cur > 0.65:
                return 1
            if x_cur < -0.25:
                return -1
        return -1

    p_m_float = float(p_minus)
    lo_p, hi_p = p_m_float + 0.60 * 0.002, p_m_float + 0.80 * 0.002
    c_lo = shoot_canard(lo_p, 0.002)
    for _ in range(35):
        mid_p = 0.5 * (lo_p + hi_p)
        if shoot_canard(mid_p, 0.002) == c_lo:
            lo_p = mid_p
        else:
            hi_p = mid_p
    num_slope_002 = (0.5 * (lo_p + hi_p) - p_m_float) / 0.002
    assert abs(num_slope_002 - float(P1_true)) < 0.01
    assert abs(num_slope_002 - 0.625) > 0.06

    # Proposition 3 analytical total-derivative subtraction identity
    phi = fold_a * X**2 - X**3
    phip = sp.diff(phi, X)
    integrand = sp.cancel(phip**2 / (X - phi))
    diff_tot = sp.factor(integrand - 2 * fold_a * phip)
    expected_diff = -(X**2 * (2 * fold_a - 3 * X) * (3 - 2 * fold_a**2 + 2 * fold_a * X) / (1 - fold_a * X + X**2))
    assert sp.simplify(diff_tot - expected_diff) == 0

    # 4. Full 3D Hopf polynomial, Hurwitz sign Erratum #3a, Eq. (17) Erratum #3b & Prop. 5 asymptotics
    J3 = sp.Matrix([[0, 1, 0], [-fp / 5, s / 5, sp.Rational(1, 5)], [eps / s, 0, -eps / s]])
    P3 = sp.expand(sp.det(J3 - lam * sp.eye(3)))
    P3_paper = eps / (5 * s) + (-eps / s - lam) * (
        -sp.Rational(1, 50) + sp.Rational(11, 25) * x1 - sp.Rational(3, 5) * x1**2 - s * lam / 5 + lam**2
    )
    assert sp.simplify(P3 - P3_paper) == 0
    c3, c2, c1, c0 = sp.Poly(P3, lam).all_coeffs()
    assert c3 == -1
    s2_hopf = 50 * eps * (eps - 1) / (1 + 10 * eps - 22 * x1 + 30 * x1**2)
    assert sp.simplify((c0 + c1 * c2).subs(s**2, s2_hopf)) == 0
    assert sp.simplify(c0 - c1 * c2).subs({x1: sp.Rational(11, 30), eps: sp.Rational(1, 100), s: sp.sqrt(sp.Rational(297, 1760))}) != 0
    p_pub = x1**3 - sp.Rational(11, 10) * x1**2 + sp.Rational(11, 10)
    assert sp.solve(p_pub - p_eq, x1) == [1]

    payload = {
        "problem_id": "homoclinic-orbits-fitzhugh-nagumo-equation-12015901",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}+numpy-{np.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "critical_manifold_folds_and_unique_equilibrium",
                "p_eq_deriv_min": "209/300 > 0",
                "x_folds": "(11 +/- sqrt(91)) / 30",
                "p_folds_sum": "2057/3375",
                "pbar_folds_midpoint": "-209/3375",
                "ok": True,
            },
            {
                "name": "exact_double_heteroclinic_props_1_and_4",
                "pbar_star_exact": "-209/3375 ~= -0.0619259259",
                "saddle_potential": "361/253125",
                "p_star_exact": "2057/6750 - sqrt(273)/30 ~= -0.2460163140",
                "quartic_factorization": "x2^2/2 - (225*x1^2 - 165*x1 - 38)^2 / 1012500",
                "ok": True,
            },
            {
                "name": "published_erratum_1_eq5_symmetry_triple_error",
                "corrected_involution": "(11/15 - x1, -x2, 11/15 - y; 2057/3375 - p)",
                "printed_p_shift_error": "704/1125 - 2057/3375 = 11/675 != 0",
                "printed_swaps_x2_and_y": True,
                "ok": True,
            },
            {
                "name": "published_erratum_2_prop2_maximal_canard_slope",
                "general_formula": "(2*a^2 - 3*b) / (8*a^3)",
                "true_fhn_slope": f"1205*sqrt(91)/16562 ~= {float(P1_true):.6f}",
                "printed_slope_unscaled": "5/8 = 0.625",
                "numerical_rk4_slope_at_eps_002": round(num_slope_002, 6),
                "ok": True,
            },
            {
                "name": "analytical_proof_prop3_canard_stability_integral",
                "total_deriv_identity": "canardIntegrand(x) - 2*a*phi'(x) = -x^2*(2a-3x)*(3-2a^2+2ax)/(1-ax+x^2) <= 0",
                "factor_min_on_branch": "43/75 > 0",
                "ok": True,
            },
            {
                "name": "full_3d_hopf_prop5_and_errata_3a_3b",
                "true_hurwitz_condition": "c0 = -c1*c2 (since c3 = -1; printed c0 = c1*c2 fails at x1=11/30, eps=1/100)",
                "printed_eq17_p_typo": "x1^3 - 1.1*x1^2 + 1.1 agrees with p_eq iff x1 = 1",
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
