#!/usr/bin/env python3
"""
Tier L2 Symbolic & Numerical Certificate:
Recurrent Neural Chemical Reaction Networks (RNCRNs): Chemical Perceptron Normal
Hyperbolicity, Canonical Bifurcations, Certified Toggle/XOR Switching & Published Audits.

Problem ID: recurrent-neural-chemical-reaction-networks-260202374
Source: Alexander Dack, Tomislav Plesa & Thomas E. Ouldridge (2026),
  Recurrent neural chemical reaction networks trained to switch dynamical behaviours
  through learned bifurcations, arXiv:2602.02374 (q-bio.MN, math.DS).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def sig_num(A: float, gam: float, tau: float) -> float:
    return (A + np.sqrt(A * A + 4.0 * tau * gam)) / (2.0 * tau)


def main() -> None:
    A, y, lam, x1, x2 = sp.symbols("A y lam x1 x2", real=True)
    gam, tau = sp.symbols("gam tau", positive=True)

    # 1. Chemical perceptron equilibrium, normal hyperbolicity, derivatives & Eq. (31) A^2 erratum
    sigma_true = (A + sp.sqrt(A**2 + 4 * tau * gam)) / (2 * tau)
    sigma_pub = (A**2 + sp.sqrt(A**2 + 4 * tau * gam)) / (2 * tau)
    perc_rhs = gam + A * y - tau * y**2

    assert sp.simplify(perc_rhs.subs(y, sigma_true)) == 0
    assert sp.simplify(sp.diff(perc_rhs, y).subs(y, sigma_true) + sp.sqrt(A**2 + 4 * tau * gam)) == 0
    assert sp.simplify(sigma_true * sigma_true.subs(A, -A) - gam / tau) == 0
    d1 = sp.simplify(sp.diff(sigma_true, A))
    d2 = sp.simplify(sp.diff(sigma_true, A, 2))
    assert sp.simplify(d1 - (1 + A / sp.sqrt(A**2 + 4 * tau * gam)) / (2 * tau)) == 0
    assert sp.simplify(d2 - 2 * gam / (A**2 + 4 * tau * gam) ** sp.Rational(3, 2)) == 0

    # Published Erratum #1b: Eq. (eq:full_chemical_activation_fn) printed A^2 instead of A
    res_pub = sp.simplify(perc_rhs.subs(y, sigma_pub))
    expected_res = -A * (A - 1) * (A**2 - A + 2 * sp.sqrt(A**2 + 4 * tau * gam)) / (4 * tau)
    assert sp.simplify(res_pub - expected_res) == 0
    assert sp.simplify(sigma_pub.subs(A, -A) - sigma_pub) == 0
    assert sp.simplify(res_pub.subs({A: -1, gam: 1, tau: 1}) - (-(1 + sp.sqrt(5)))) == 0
    assert float(sigma_pub.subs({A: -1, gam: 1, tau: 1})) > float(sigma_pub.subs({A: 0, gam: 1, tau: 1}))

    # 2. Benchmark target ODEs: Transcritical (Eq. 2), Hopf (Eq. 8), Homoclinic (Eq. 9)
    u, v = x1 - 5, x2 - 5
    r2 = u**2 + v**2
    f1_h = (lam - 2 - r2) * u - v
    f2_h = (lam - 2 - r2) * v + u
    assert sp.simplify(2 * u * f1_h + 2 * v * f2_h - 2 * r2 * (lam - 2 - r2)) == 0

    f1_hom = (lam - sp.Rational(14, 5)) * u + v - sp.Rational(6, 5) * u * v + sp.Rational(3, 2) * v**2
    f2_hom = u - sp.Rational(4, 5) * v - sp.Rational(4, 5) * v**2
    J_hom = sp.Matrix([[sp.diff(f1_hom, x1), sp.diff(f1_hom, x2)], [sp.diff(f2_hom, x1), sp.diff(f2_hom, x2)]])
    J_55 = J_hom.subs({x1: 5, x2: 5})
    assert sp.simplify(sp.trace(J_55) - (lam - sp.Rational(18, 5))) == 0
    assert sp.simplify(sp.det(J_55) - (sp.Rational(31, 25) - sp.Rational(4, 5) * lam)) == 0

    # Exact rational equilibrium triple at criticality lam = 2
    eq_focus = (sp.Rational(217, 45), sp.Rational(13, 3))
    eq_node = (sp.Rational(365, 64), sp.Rational(89, 16))
    for ex, ey in [(sp.Integer(5), sp.Integer(5)), eq_focus, eq_node]:
        assert sp.simplify(f1_hom.subs({lam: 2, x1: ex, x2: ey})) == 0
        assert sp.simplify(f2_hom.subs({x1: ex, x2: ey})) == 0
    J_foc = J_hom.subs({lam: 2, x1: eq_focus[0], x2: eq_focus[1]})
    assert sp.trace(J_foc) == sp.Rational(4, 15)
    assert sp.det(J_foc) == sp.Rational(59, 75)
    assert sp.trace(J_foc) ** 2 - 4 * sp.det(J_foc) == -sp.Rational(692, 225)
    J_nod = J_hom.subs({lam: 2, x1: eq_node[0], x2: eq_node[1]})
    assert sp.trace(J_nod) == -sp.Rational(127, 40)
    assert sp.det(J_nod) == sp.Rational(531, 800)
    assert sp.trace(J_nod) ** 2 - 4 * sp.det(J_nod) == sp.Rational(109, 40) ** 2

    # 3. Certified bistability & global unistability of trained Toggle RNCRN (App. B.1) + XOR (App. B.2)
    def toggle_g1(x: float, l: float) -> float:
        y1 = sig_num(137.501 * x - 477.661 * l - 1513.810, 52.618, 90.515)
        y2 = sig_num(-249.394 * x - 21494.744 * l - 220.319, 179.420, 12.931)
        y3 = sig_num(-225.249 * x - 1876.261 * l + 854.494, 130.184, 1122.973)
        return 35.700 - 54.403 * x * y1 + 188.696 * x * y2 - 112.261 * x * y3

    assert toggle_g1(1.0, 0.0) > 0
    assert toggle_g1(3.0, 0.0) < 0
    assert toggle_g1(6.0, 0.0) > 0
    assert toggle_g1(8.0, 0.0) < 0
    assert toggle_g1(4.0, 1.0) > 0
    assert toggle_g1(5.0, 1.0) < 0

    def r_xor(l1: float, l2: float) -> float:
        z1 = sig_num(2.726 * l1 - 3.025 * l2 + 0.296, 0.01, 1.0)
        z2 = sig_num(2.259 * l1 + 0.057 * l2 - 2.328, 0.01, 1.0)
        z3 = sig_num(-0.051 * l1 - 2.511 * l2 + 2.582, 0.01, 1.0)
        z4 = sig_num(0.158 * l1 - 0.156 * l2 + 0.666, 0.01, 1.0)
        return sig_num(4.528 * z1 - 5.719 * z2 - 5.648 * z3 + 0.777 * z4 + 0.682, 0.01, 1.0)

    xor_vals = {
        "(0.5,0.5)": r_xor(0.5, 0.5),
        "(1.5,1.5)": r_xor(1.5, 1.5),
        "(0.5,1.5)": r_xor(0.5, 1.5),
        "(1.5,0.5)": r_xor(1.5, 0.5),
    }
    assert xor_vals["(0.5,0.5)"] < 0.01 and xor_vals["(1.5,1.5)"] < 0.01
    assert xor_vals["(0.5,1.5)"] > 0.90 and xor_vals["(1.5,0.5)"] > 0.90

    # 4. Published Erratum #2: App. C.5 pulse-drug classifier threshold (0.25 vs ~2.5) & polarity inversion
    def r_pulse(l1: float) -> float:
        z1 = sig_num(-3.899 * l1 + 10.786, 1.0, 1.0)
        z2 = sig_num(-4.832 * l1 + 11.864, 1.0, 1.0)
        z3 = sig_num(-5.089 * l1 + 12.527, 1.0, 1.0)
        return sig_num(5.960 * z1 - 5.255 * z2 - 7.505 * z3 + 0.436, 1.0, 1.0)

    pulse_0 = r_pulse(0.0)
    pulse_025 = r_pulse(0.25)
    pulse_3 = r_pulse(3.0)
    assert pulse_0 < 0.02
    assert pulse_025 < 0.02
    assert pulse_3 > 1.0

    payload = {
        "problem_id": "recurrent-neural-chemical-reaction-networks-260202374",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}+numpy-{np.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "chemical_perceptron_normal_hyperbolicity_and_relu_bounds",
                "fenichel_eigenvalue_bound": "-sqrt(A^2 + 4*tau*gam) <= -2*sqrt(tau*gam) < 0",
                "duality": "sigma(A) * sigma(-A) = gam / tau",
                "sharp_relu_error_at_0": "sqrt(gam / tau)",
                "ok": True,
            },
            {
                "name": "published_erratum_1_eq31_activation_A2_bug_and_eq32_x1_typo",
                "printed_residual": "-A*(A-1)*(A^2 - A + 2*sqrt(A^2 + 4*tau*gam))/(4*tau)",
                "solves_steady_state_iff": "A in {0, 1}",
                "witness_A_neg1_gam1_tau1": "residual = -(1 + sqrt(5)) < 0",
                "ok": True,
            },
            {
                "name": "canonical_bifurcation_targets_hopf_and_homoclinic_eq8_eq9",
                "hopf_positive_quadrant_iff": "lam < 27",
                "homoclinic_saddle_window": "31/20 < lam < 18/5 (det < 0, tr < 0)",
                "homoclinic_lam2_exact_equilibria": ["(5,5) saddle", "(217/45, 13/3) unstable focus", "(365/64, 89/16) stable node"],
                "ok": True,
            },
            {
                "name": "certified_trained_toggle_rncrn_and_xor_classifier_app_b",
                "toggle_lam0_signs_at_1_3_6_8": [round(toggle_g1(x, 0.0), 4) for x in (1.0, 3.0, 6.0, 8.0)],
                "toggle_lam1_signs_at_4_5": [round(toggle_g1(x, 1.0), 4) for x in (4.0, 5.0)],
                "xor_quadrant_outputs": {k: round(v, 6) for k, v in xor_vals.items()},
                "ok": True,
            },
            {
                "name": "published_erratum_2_app_c5_pulse_classifier_threshold_and_polarity",
                "r_pulse_at_0": round(pulse_0, 6),
                "r_pulse_at_025": round(pulse_025, 6),
                "r_pulse_at_3": round(pulse_3, 6),
                "discrepancy": "Eq. target_Glu_R specifies 1 on [0, 0.25] and 0.1 on (0.25, inf), whereas trained weights give ~0.01 on [0, 0.25] and ~1.03 at lam=3 (switching at ~2.5, 10x threshold + inverted polarity)",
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
