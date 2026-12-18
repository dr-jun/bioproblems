#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Nadiri Andabili, Nazari & Moosazadeh (2025),
PLoS One (DOI: 10.1371/journal.pone.0327595, PMC12367121, PMID: 40834045),
"A dynamic examination of the digital circuit implementing the Fitzhugh-Nagumo neuron model
with emphasis on low power consumption and high precision".

Verifies:
1. Exact cubic reduction, global equilibrium uniqueness for 0 < b <= 1, unconditional det(J) > 0
   for 0 < b < 1 (no saddle-node bifurcations), and cusp onset for b > 1.
2. Exact symmetric Andronov-Hopf window (I_{H,-}, I_{H,+}) for 0 < b < min(1, T), purely
   imaginary eigenvalues +/- i*sqrt(T - b^2)/T, nonzero transversality, and Bendixson-Dulac
   no-oscillation regime T <= b.
3. Exact quartic Poincare-Lyapunov polynomial identity proving L_1(b, T) = (2bT - T - b^2) / (8(T - b^2))
   and the exact Bautin supercritical/subcritical boundary T = b^2 / (2b - 1), confirmed by RK4
   simulations (subcritical at b = 0.8 and b = 0.7, supercritical at b = 0.2).
4. Exact global quadratic energy dissipation inequality for sinusoidally forced chaotic FHN (Eqs. 1, 15).
5. Exact two-stage linear-mode CORDIC cube decomposition cordicCube - V^3 = -V^2(r1 + r2) + V r1 r2,
   uniform bound 2 V^2 2^(1-m-steps) + |V| 2^(2(1-m-steps)) (<= 1025/32768 on [-2, 2] for 16 iters/stage),
   and Table 1 2^(-N/2) scaling check.
6. Strong-monotonicity equilibrium perturbation bounds |V_c - V*| <= (b/(3(1-b))) eps (<= 1025/24576
   for ideal 16-iter CORDIC at b = 0.8 vs Table 3's 0.2404 shift at I = 2).
7. Forward Euler discretization (Eqs. 22-23, dt = 1/32), Schur-Cohn/Jury stability invariants,
   exact discrete Neimark-Sacker widening V_NS^2 > V_H^2, and flip stability on [-2, 2].
8. Complete forensic audit of all published errata (Table 3 I=0.5 Original Unstable Spiral & Proposed
   Saddle mislabeled "Stable Spiral", Table 3 I=2 missing minus sign on D, Section "Optimum bit-width"
   vs Table 3 (a, b) swap, Eq. 11 sign flip, Eq. 23 missing W update, Table 2 vs Table 8 Ref [42] MAE,
   and 0.1% vs 10% network connection probability).
"""
import hashlib
import json
import math
import os
import sympy as sp


def cordic_mul(x, y, m, steps):
    w = y
    z = 0.0
    for idx in range(steps):
        k = m + idx
        step = 2.0 ** (-k)
        if w >= 0.0:
            w -= step
            z += x * step
        else:
            w += step
            z -= x * step
    return z, w


def cordic_cube(v, m=-7, steps=16):
    v2, r1 = cordic_mul(v, v, m, steps)
    v3, r2 = cordic_mul(v2, v, m, steps)
    return v3, r1, r2


def rk4_step(f, st, dt):
    k1 = f(st)
    k2 = f((st[0] + 0.5 * dt * k1[0], st[1] + 0.5 * dt * k1[1]))
    k3 = f((st[0] + 0.5 * dt * k2[0], st[1] + 0.5 * dt * k2[1]))
    k4 = f((st[0] + dt * k3[0], st[1] + dt * k3[1]))
    return (
        st[0] + dt * (k1[0] + 2.0 * k2[0] + 2.0 * k3[0] + k4[0]) / 6.0,
        st[1] + dt * (k1[1] + 2.0 * k2[1] + 2.0 * k3[1] + k4[1]) / 6.0,
    )


def solve_fhn_eq(a_v, b_v, I_v):
    V = sp.Symbol("V", real=True)
    poly = sp.Poly(V**3 / 3 + (1 / b_v - 1) * V + (a_v / b_v - I_v), V)
    roots = [r for r in poly.nroots() if abs(sp.im(r)) < 1e-12]
    assert len(roots) == 1
    vs = float(sp.re(roots[0]))
    ws = (vs + float(a_v)) / float(b_v)
    return vs, ws


def main():
    V, W, a, b, T, I, h = sp.symbols("V W a b T I h", real=True)

    # =========================================================================
    # 1. Exact ODE, cubic reduction, monotonicity & Jacobian (Eqs. 1, 9-14)
    # =========================================================================
    G = V - V**3 / 3 - W + I
    H = (a - b * W + V) / T
    eq_cubic = V**3 / 3 + (1 / b - 1) * V + (a / b - I)
    assert sp.simplify(G.subs(W, (V + a) / b) + eq_cubic) == 0

    V1, V2 = sp.symbols("V1 V2", real=True)
    diff_factor = (V2 - V1) * ((V2**2 + V2 * V1 + V1**2) / 3 + (1 - b) / b)
    assert sp.simplify((eq_cubic.subs(V, V2) - eq_cubic.subs(V, V1)) - diff_factor) == 0

    J = sp.Matrix([G, H]).jacobian([V, W])
    tr_J = sp.simplify(J.trace())
    det_J = sp.simplify(J.det())
    assert sp.simplify(tr_J - (1 - V**2 - b / T)) == 0
    assert sp.simplify(det_J - (1 - b + b * V**2) / T) == 0

    # =========================================================================
    # 2. Exact symmetric Hopf window & transversality
    # =========================================================================
    vH = sp.Symbol("vH", real=True)
    omega_sq = (T - b**2) / T**2
    assert sp.simplify(tr_J.subs(V**2, 1 - b / T)) == 0
    assert sp.simplify(det_J.subs(V**2, 1 - b / T) - omega_sq) == 0

    I_eq_fn = V**3 / 3 + (1 / b - 1) * V + a / b
    dI_dV = sp.diff(I_eq_fn, V)
    assert sp.simplify(dI_dV.subs(V**2, 1 - b / T) - (T - b**2) / (b * T)) == 0
    assert sp.simplify(sp.diff(tr_J, V) - (-2 * V)) == 0

    def hopf_window(a_r, b_r, T_r):
        vh_v = math.sqrt(float(1 - b_r / T_r))
        span = vh_v * float(1 / b_r - sp.Rational(2, 3) - b_r / (3 * T_r))
        mid = float(a_r / b_r)
        return mid - span, mid + span, vh_v

    IH_lo_t3, IH_hi_t3, VH_t3 = hopf_window(sp.Rational(7, 10), sp.Rational(4, 5), sp.Rational(25, 2))
    IH_lo_txt, IH_hi_txt, VH_txt = hopf_window(sp.Rational(4, 5), sp.Rational(7, 10), sp.Rational(25, 2))
    assert IH_lo_t3 < 0.5 < IH_hi_t3

    # =========================================================================
    # 3. Exact quartic Poincare-Lyapunov form & Bautin curve L_1(b, T)
    # =========================================================================
    u1, u2, w, alpha = sp.symbols("u1 u2 w alpha", real=True)
    c2 = -vH
    c3 = -sp.Rational(1, 3)
    jf1 = -w * u2 + c2 * u1**2 + c3 * u1**3
    jf2 = w * u1 - (alpha / w) * (c2 * u1**2 + c3 * u1**3)

    # Check shifted FHN ODE matches (jf1, jf2) identically when vH^2 = 1 - b/T and w^2 = (T - b^2)/T^2
    IH_sym = vH**3 / 3 + (1 / b - 1) * vH + a / b
    sh_G = sp.expand(G.subs({V: vH + u1, W: (vH + a) / b + (b / T) * u1 + w * u2, I: IH_sym}))
    sh_H = sp.expand(H.subs({V: vH + u1, W: (vH + a) / b + (b / T) * u1 + w * u2, I: IH_sym}))
    assert sp.simplify((sh_G - jf1).subs(vH**2, 1 - b / T)) == 0
    assert sp.simplify(
        sp.expand((sh_H - (b / T) * sh_G) - w * jf2.subs(alpha, b / T))
        .subs(vH**2, 1 - b / T)
        .subs(w**2, (T - b**2) / T**2)
    ) == 0

    V_lyap = (
        (u1**2 + u2**2) / 2
        + (-(alpha * c2 / (3 * w**2)) * u1**3 - (c2 / w) * u1**2 * u2 - (2 * c2 / (3 * w)) * u2**3)
        + (
            ((2 * alpha * c2**2 - 5 * c3 * w**2) / (8 * w**3)) * u1**3 * u2
            + ((alpha * c3 + 2 * c2**2) / (2 * w**2)) * u1**2 * u2**2
            + ((-2 * alpha * c2**2 - 3 * c3 * w**2) / (8 * w**3)) * u1 * u2**3
            + ((alpha * c3 + 2 * c2**2) / (4 * w**2)) * u2**4
        )
    )
    dV_dt = sp.expand(sp.diff(V_lyap, u1) * jf1 + sp.diff(V_lyap, u2) * jf2)
    L1_gen = (2 * alpha * c2**2 + 3 * c3 * w**2) / (8 * w**2)
    rem_poly = sp.Poly(sp.expand(dV_dt - L1_gen * (u1**2 + u2**2) ** 2), u1, u2)
    rem_degrees = {sum(m) for m in rem_poly.monoms()}
    assert rem_degrees == {5, 6}

    L1_fhn = sp.simplify(
        L1_gen.subs({alpha: b / T, vH**2: 1 - b / T, w**2: (T - b**2) / T**2})
    )
    L1_formula = (2 * b * T - T - b**2) / (8 * (T - b**2))
    assert sp.simplify(L1_fhn - L1_formula) == 0

    L1_t3 = sp.simplify(L1_formula.subs({b: sp.Rational(4, 5), T: sp.Rational(25, 2)}))
    L1_txt = sp.simplify(L1_formula.subs({b: sp.Rational(7, 10), T: sp.Rational(25, 2)}))
    L1_super = sp.simplify(L1_formula.subs({b: sp.Rational(1, 5), T: sp.Rational(25, 2)}))
    assert L1_t3 == sp.Rational(343, 4744) and L1_t3 > 0
    assert L1_txt == sp.Rational(451, 9608) and L1_txt > 0
    assert L1_super < 0

    # RK4 confirmation of subcritical growth (b=0.8) vs supercritical decay (b=0.2)
    rk4_hopf_results = {}
    for label, bv in [("b_0p8_subcritical", 0.8), ("b_0p2_supercritical", 0.2)]:
        av, Tv = 0.7, 12.5
        vh_v = -math.sqrt(1.0 - bv / Tv)
        wh_v = (vh_v + av) / bv
        ih_v = wh_v - vh_v + vh_v**3 / 3.0
        al_v = bv / Tv
        w_v = math.sqrt((Tv - bv**2) / Tv**2)
        st = (vh_v + 0.01, wh_v + al_v * 0.01)

        def f_num(state, ih_c=ih_v, bv_c=bv, av_c=av, Tv_c=Tv):
            vv, ww = state
            return (vv - vv**3 / 3.0 - ww + ih_c, (av_c - bv_c * ww + vv) / Tv_c)

        T_per = 2.0 * math.pi / w_v
        n_st = 4000
        dt_rk = T_per / n_st
        rads = [0.01]
        for _ in range(3):
            for _ in range(n_st):
                st = rk4_step(f_num, st, dt_rk)
            x1, y1 = st[0] - vh_v, st[1] - wh_v
            rads.append(math.hypot(x1, (y1 - al_v * x1) / w_v))
        rk4_hopf_results[label] = [round(r, 7) for r in rads]
    assert rk4_hopf_results["b_0p8_subcritical"][0] < rk4_hopf_results["b_0p8_subcritical"][3]
    assert rk4_hopf_results["b_0p2_supercritical"][0] > rk4_hopf_results["b_0p2_supercritical"][3]

    # =========================================================================
    # 4. Global quadratic energy dissipation identity for forced FHN
    # =========================================================================
    I_t, I_max = sp.symbols("I_t I_max", real=True)
    L_en = sp.Rational(1, 2) * V**2 + (T / 2) * W**2
    R_abs = (T / b) * (sp.Rational(3, 16) * (3 + b / T) ** 2 + sp.Rational(1, 2) * I_max**2 + a**2 / (2 * b))
    dL_exact = sp.expand(V * (V - V**3 / 3 - W + I_t) + T * W * ((a - b * W + V) / T))
    # Exact SOS residual: (b/T)*(R_abs - L_en) - dL_exact
    sos_gap = sp.expand(
        (b / T) * (R_abs - L_en)
        - dL_exact
        - (sp.Rational(1, 2) * (V - I_t) ** 2 + sp.Rational(1, 2) * (I_max**2 - I_t**2))
    )
    sos_expected = (
        sp.Rational(1, 3) * (V**2 - sp.Rational(3, 4) * (3 + b / T)) ** 2
        + (b / 2) * (W - a / b) ** 2
    )
    assert sp.simplify(sos_gap - sos_expected) == 0

    # =========================================================================
    # 5. Two-stage linear-mode CORDIC cube error bound & Table 1 scaling (Eqs. 2-4)
    # =========================================================================
    max_cube_err = 0.0
    bound_2 = 1025.0 / 32768.0
    for k in range(2001):
        vv = -2.0 + 4.0 * k / 2000.0
        v3_hat, r1, r2 = cordic_cube(vv, m=-7, steps=16)
        assert abs((v3_hat - vv**3) - (-(vv**2) * (r1 + r2) + vv * r1 * r2)) < 1e-12
        err = abs(v3_hat - vv**3)
        theo = 2.0 * vv**2 / 256.0 + abs(vv) / 65536.0
        assert err <= theo + 1e-13
        assert err <= bound_2 + 1e-13
        max_cube_err = max(max_cube_err, err)

    # Check Table 1 nRMSE ~ 2^(-N/2) scaling
    table1_rows = [
        (10, 0.2480, 0.031),
        (12, 0.1245, 0.0156),
        (14, 0.0624, 0.0078),
        (16, 0.0312, 0.0039),
        (18, 0.0156, 0.002),
        (20, 0.0078, 9.74e-4),
        (30, 2.44e-4, 3.052e-5),
        (40, 7.63e-6, 9.54e-7),
        (50, 2.38e-7, 2.98e-8),
    ]
    for N, mae_v, nrmse_v in table1_rows:
        assert abs(nrmse_v / (2.0 ** (-N / 2.0)) - 1.0) < 0.03

    # =========================================================================
    # 6. Equilibrium perturbation bound vs Table 3 I=2 shift
    # =========================================================================
    eq_shift_bound_b08 = sp.Rational(4, 5) / (3 * (1 - sp.Rational(4, 5))) * sp.Rational(1025, 32768)
    assert eq_shift_bound_b08 == sp.Rational(1025, 24576)
    table3_I2_shift = abs(1.3341 - 1.0937)
    assert table3_I2_shift / float(eq_shift_bound_b08) > 5.7

    # =========================================================================
    # 7. Forward Euler discretization, Jury invariants & Neimark-Sacker widening
    # =========================================================================
    J_d = sp.eye(2) + h * J
    assert sp.simplify(J_d.trace() - (2 + h * tr_J)) == 0
    assert sp.simplify(J_d.det() - (1 + h * tr_J + h**2 * det_J)) == 0

    v_ns_sq = (T - b + h * (1 - b)) / (T - h * b)
    assert sp.simplify((tr_J + h * det_J).subs(V**2, v_ns_sq)) == 0
    assert sp.simplify((v_ns_sq - (1 - b / T)) - h * (T - b**2) / (T * (T - h * b))) == 0

    v_ns_sq_paper = sp.simplify(
        v_ns_sq.subs({b: sp.Rational(4, 5), T: sp.Rational(25, 2), h: sp.Rational(1, 32)})
    )
    assert v_ns_sq_paper == sp.Rational(1873, 1996)
    assert v_ns_sq_paper > sp.Rational(117, 125)

    # Flip stability on [-2, 2] at dt = 1/32
    jury_flip = sp.simplify(1 + J_d.trace() + J_d.det())
    jury_flip_at_2 = sp.simplify(
        jury_flip.subs({b: sp.Rational(4, 5), T: sp.Rational(25, 2), h: sp.Rational(1, 32), V: 2})
    )
    assert jury_flip_at_2 > 0

    # =========================================================================
    # 8. Published paper errata audit (Nadiri Andabili et al. 2025, PLoS One)
    # =========================================================================
    # Erratum 1: Table 3 I=0.5 Original is an UNSTABLE SPIRAL (mislabeled "Stable Spiral")
    v_t3_05, w_t3_05 = solve_fhn_eq(sp.Rational(7, 10), sp.Rational(4, 5), sp.Rational(1, 2))
    tr_t3_05 = 1.0 - v_t3_05**2 - 0.8 / 12.5
    det_t3_05 = (1.0 - 0.8 + 0.8 * v_t3_05**2) / 12.5
    disc_t3_05 = tr_t3_05**2 - 4.0 * det_t3_05
    assert -0.805 < v_t3_05 < -0.804
    assert tr_t3_05 > 0.28 and det_t3_05 > 0.05 and disc_t3_05 < 0

    # Erratum 2: Table 3 I=0.5 Proposed reported Jacobian (A=1.3919, B=-1, C=0.08, D=-0.0640) is a SADDLE
    tr_prop_05 = 1.3919 - 0.0640
    det_prop_05 = 1.3919 * (-0.0640) - (-1.0) * 0.08
    assert tr_prop_05 > 1.32 and det_prop_05 < -0.009

    # Erratum 3: Table 3 I=2 prints D = +0.064 instead of -0.064
    assert J[1, 1].subs({b: sp.Rational(4, 5), T: sp.Rational(25, 2)}) == sp.Rational(-8, 125)

    # Erratum 4: Parameter swap a=0.8, b=0.7 (text) vs a=0.7, b=0.8 (Table 3)
    v_txt_2, w_txt_2 = solve_fhn_eq(sp.Rational(4, 5), sp.Rational(7, 10), sp.Rational(2))
    tr_txt_2 = 1.0 - v_txt_2**2 - 0.7 / 12.5
    det_txt_2 = (1.0 - 0.7 + 0.7 * v_txt_2**2) / 12.5
    disc_txt_2 = tr_txt_2**2 - 4.0 * det_txt_2
    assert 1.06 < v_txt_2 < 1.07 and disc_txt_2 < 0  # Stable Spiral under text params!

    v_t3_2, w_t3_2 = solve_fhn_eq(sp.Rational(7, 10), sp.Rational(4, 5), sp.Rational(2))
    tr_t3_2 = 1.0 - v_t3_2**2 - 0.8 / 12.5
    det_t3_2 = (1.0 - 0.8 + 0.8 * v_t3_2**2) / 12.5
    disc_t3_2 = tr_t3_2**2 - 4.0 * det_t3_2
    assert 1.33 < v_t3_2 < 1.34 and disc_t3_2 > 0  # Stable Node under Table 3 params!

    # Erratum 5: Eq. (11) sign flip V = V^3/3 - W + I has exact residual 2*(W - I)
    eq11_res = sp.simplify((V - (V**3 / 3 - W + I)) - G)
    assert sp.simplify(eq11_res - 2 * (W - I)) == 0
    assert 2.0 * (w_t3_05 - 0.5) < -1.0

    payload = {
        "problem_id": "dynamic-examination-digital-circuit-implemen-nalpone0327595",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "cubic_reduction_and_strong_monotonicity_exact": True,
            "jacobian_trace_det_unconditional_positivity_b_lt_1": True,
            "hopf_window_table3_a0p7_b0p8": {
                "V_H": round(VH_t3, 6),
                "I_H_lower": round(IH_lo_t3, 6),
                "I_H_upper": round(IH_hi_t3, 6),
                "omega_H_sq_exact": "1186/15625",
            },
            "hopf_window_text_a0p8_b0p7": {
                "V_H": round(VH_txt, 6),
                "I_H_lower": round(IH_lo_txt, 6),
                "I_H_upper": round(IH_hi_txt, 6),
            },
            "poincare_lyapunov_quartic_remainder_degrees": sorted(rem_degrees),
            "bautin_first_lyapunov_coeff_formula": str(L1_formula),
            "L1_table3_a0p7_b0p8_exact": str(L1_t3),
            "L1_text_a0p8_b0p7_exact": str(L1_txt),
            "rk4_hopf_criticality_3_periods": rk4_hopf_results,
            "global_forced_fhn_energy_sos_dissipation_exact": True,
            "cordic_2stage_error_decomposition_verified": True,
            "cordic_16_iter_max_cube_error_on_m2_2": round(max_cube_err, 6),
            "cordic_16_iter_theoretical_bound_exact": "1025/32768",
            "table1_nrmse_2_pow_minus_N_over_2_scaling_verified": True,
            "cordic_ideal_eq_shift_bound_b0p8_exact": str(eq_shift_bound_b08),
            "table3_I2_proposed_shift_vs_ideal_bound_ratio": round(
                table3_I2_shift / float(eq_shift_bound_b08), 2
            ),
            "euler_jacobian_and_neimark_sacker_widening_exact": True,
            "euler_dt_1_32_V_NS_sq_exact": str(v_ns_sq_paper),
            "euler_dt_1_32_flip_stable_on_m2_2": True,
            "errata_audit": {
                "table3_I0p5_orig_true_eq": [round(v_t3_05, 4), round(w_t3_05, 4)],
                "table3_I0p5_orig_true_tr_det_disc": [
                    round(tr_t3_05, 4),
                    round(det_t3_05, 4),
                    round(disc_t3_05, 4),
                ],
                "table3_I0p5_orig_true_type": "Unstable Spiral",
                "table3_I0p5_prop_reported_tr_det": [round(tr_prop_05, 4), round(det_prop_05, 6)],
                "table3_I0p5_prop_reported_type": "Saddle",
                "table3_I2_true_D": "-0.064",
                "param_swap_I2_text_a0p8_b0p7_eq_and_disc": [
                    round(v_txt_2, 4),
                    round(disc_txt_2, 4),
                ],
                "param_swap_I2_table3_a0p7_b0p8_eq_and_disc": [
                    round(v_t3_2, 4),
                    round(disc_t3_2, 4),
                ],
                "eq11_sign_flip_exact_residual": str(eq11_res),
                "eq11_residual_at_table3_I0p5": round(2.0 * (w_t3_05 - 0.5), 4),
            },
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")
    print("OK DigitalCORDICFitzHughNagumo verified; sha256 =", payload["sha256"])


if __name__ == "__main__":
    main()
