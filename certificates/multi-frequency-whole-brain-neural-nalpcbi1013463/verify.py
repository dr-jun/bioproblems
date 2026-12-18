#!/usr/bin/env python3
"""Independent SymPy verification for Coronel-Oliveros et al. (2026), PLOS Comput. Biol. (PMC13183287).

Verifies:
1. Sigmoid firing-rate bounds, derivative S'(v) = r S(v)(1 - S(v)/zmax), maximal slope at vth,
   and exact inverse v*(rho) (v*(2.5) = 6 mV at Table 2 default).
2. Alpha-function PSP kernel h(t) = A a t exp(-a t) satisfies h'' + 2 a h' + a^2 h = 0.
3. Table 2 exact DC gain invariance (A/a = 13/400, B/b = 11/25) and published readout minus-sign
   erratum audit (Formulas 10-12: exact cancellation at r_alpha = 1/2, sign flip at r_alpha = 0).
4. Published long-range coupling scaling erratum audit (Formula 7: 4/121 = 1/30.25 gamma distortion).
5. Homeostatic ISP closed-form affine law C4*(p, rho) and exact 7x7 Jacobian determinant identity
   det(J7) = -B a^4 b s0 zinh^2 (C4 - C4min) / (C tau) proving no saddle-node on C4 > C4min.
"""
import hashlib
import json
import os
import sympy as sp


def main():
    v, t = sp.symbols("v t", real=True)
    A, a, B, b, zmax, r, vth, rho, p_in = sp.symbols("A a B b zmax r vth rho p_in", positive=True)
    C, C1, C2, C3, c4, c4min, tau = sp.symbols("C C1 C2 C3 c4 c4min tau", positive=True)
    s0, s1, s2, zinh = sp.symbols("s0 s1 s2 zinh", positive=True)

    # 1. Sigmoid derivative and inverse
    S = zmax / (1 + sp.exp(-r * (v - vth)))
    dS = sp.simplify(sp.diff(S, v) - r * S * (1 - S / zmax))
    assert dS == 0
    assert sp.simplify(sp.diff(S, v).subs(v, vth) - r * zmax / 4) == 0
    v_star = vth - (1 / r) * sp.log(zmax / rho - 1)
    assert sp.simplify(S.subs(v, v_star) - rho) == 0

    # Table 2 default check
    assert sp.simplify(v_star.subs({zmax: 5, r: sp.Rational(56, 100), vth: 6, rho: sp.Rational(5, 2)}) - 6) == 0

    # 2. Alpha-function PSP kernel ODE
    h = A * a * t * sp.exp(-a * t)
    assert sp.simplify(sp.diff(h, t, 2) + 2 * a * sp.diff(h, t) + a**2 * h) == 0
    assert h.subs(t, 0) == 0
    assert sp.diff(h, t).subs(t, 0) == A * a
    assert sp.solve(sp.diff(h, t), t) == [1 / a]

    # 3. Table 2 exact DC gain invariance & Formulas 10-12 minus-sign erratum
    A_a, a_a = sp.Rational(39, 10), sp.Integer(120)
    B_a, b_a = sp.Rational(264, 10), sp.Integer(60)
    a_g, b_g = sp.Integer(660), sp.Integer(330)
    A_g = sp.Rational(325, 10) * a_g / 1000
    B_g = sp.Integer(440) * b_g / 1000
    assert A_a / a_a == sp.Rational(13, 400)
    assert A_g / a_g == sp.Rational(13, 400)
    assert B_a / b_a == sp.Rational(11, 25)
    assert B_g / b_g == sp.Rational(11, 25)

    r_al, x_eq = sp.symbols("r_al x_eq", real=True)
    assert sp.simplify(r_al * x_eq + (1 - r_al) * x_eq - x_eq) == 0
    assert sp.simplify((r_al * x_eq - (1 - r_al) * x_eq).subs(r_al, sp.Rational(1, 2))) == 0
    assert sp.simplify((r_al * x_eq - (1 - r_al) * x_eq).subs(r_al, 0) + x_eq) == 0

    # 4. Formula 7 long-range coupling scaling audit
    corrected_ratio = ((A_g * a_g) / a_g**2) / ((A_a * a_a) / a_a**2)
    printed_ratio = (1 / a_g**2) / (1 / a_a**2)
    assert corrected_ratio == 1
    assert printed_ratio == sp.Rational(4, 121)

    # 5. Exact 7x7 Jacobian determinant on interior homeostatic branch
    g = zinh * s0 * (c4 - c4min) / (tau * C)
    J7 = sp.Matrix(
        [
            [0, 1, 0, 0, 0, 0, 0],
            [-(a**2), -2 * a, A * a * s0, 0, -A * a * s0, 0, 0],
            [0, 0, 0, 1, 0, 0, 0],
            [A * a * C1 * C2 * s1, 0, -(a**2), -2 * a, 0, 0, 0],
            [0, 0, 0, 0, 0, 1, 0],
            [B * b * c4 * C3 * s2, 0, 0, 0, -(b**2), -2 * b, B * b * zinh],
            [0, 0, g, 0, -g, 0, 0],
        ]
    )
    detJ7 = sp.factor(J7.det())
    expected_det = -B * a**4 * b * s0 * zinh**2 * (c4 - c4min) / (C * tau)
    assert sp.simplify(detJ7 - expected_det) == 0

    # Table 2 numerical witnesses at rho = 2.5 and rho = 3.5 (p = 220, C4min = 0)
    def S_num(val):
        return 5 / (1 + sp.exp(-sp.Rational(56, 100) * (val - 6)))

    witnesses = {}
    for rho_r in [sp.Rational(5, 2), sp.Rational(7, 2)]:
        vs = v_star.subs({zmax: 5, r: sp.Rational(56, 100), vth: 6, rho: rho_r})
        x0s = (A_a / a_a) * rho_r
        s_c1 = S_num(135 * x0s)
        s_c3 = S_num(sp.Rational(135, 4) * x0s)
        x1s = (A_a / a_a) * (220 + 108 * s_c1)
        c4s = (x1s - vs) / ((B_a / b_a) * s_c3)
        pcrit0 = (a_a / A_a) * vs - 108 * s_c1
        witnesses[str(float(rho_r))] = {
            "v_star_mV": round(float(sp.N(vs)), 8),
            "x0_star_mV": round(float(sp.N(x0s)), 8),
            "C4_star_at_p220": round(float(sp.N(c4s)), 8),
            "p_crit_at_C4min_0": round(float(sp.N(pcrit0)), 8),
        }

    payload = {
        "problem_id": "multi-frequency-whole-brain-neural-nalpcbi1013463",
        "verified": True,
        "checks": {
            "sigmoid_derivative_and_inverse": True,
            "psp_alpha_kernel_ode": True,
            "table2_dc_gains": {"A_over_a": "13/400", "B_over_b": "11/25"},
            "erratum_formulas_10_12_minus_sign_cancellation_at_r_half": True,
            "erratum_formula_7_gamma_coupling_attenuation_ratio": "4/121",
            "jacobian7D_det_exact_cancellation": str(detJ7),
            "no_saddle_node_on_interior_homeostatic_branch": True,
            "table2_witnesses": witnesses,
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")
    print("OK JansenRitHomeostaticPlasticity verified; sha256 =", payload["sha256"])


if __name__ == "__main__":
    main()
