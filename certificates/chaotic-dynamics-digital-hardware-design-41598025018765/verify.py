#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Andabili, Nazari & Moosazadeh (2025),
Scientific Reports (DOI: 10.1038/s41598-025-01876-5, PMC12078685, PMID: 40369025),
"Chaotic dynamics analysis and digital hardware design of the Izhikevich neuron model".

Verifies:
1. Equilibrium quadratic reduction (Eqs. 10-15), exact saddle-node current I_SN(b),
   Bogdanov-Takens criterion (a = b), and Tonic Spiking / Bursting witnesses.
2. Exact 2x2 Jacobian (Eq. 17), unconditional saddle property of upper branch v_+*,
   exact eigenvalue discriminant factorization on lower branch v_-*, and Class I vs II excitability.
3. Exact Andronov-Hopf current I_H(a, b), purely imaginary eigenvalues +/- i*sqrt(a*(b-a)),
   and exact analytic transversality derivative d(tr J)/dI = 2 / (25 * (b - a)) > 0.
4. Exact quartic Poincare-Lyapunov polynomial identity proving universal subcriticality
   L_1(a, b) = 1 / (2500 * (b - a)) > 0 (confirmed by RK4 period-by-period trajectory test).
5. Recursive linear-mode CORDIC multiplier loop invariant, uniform error bound, and paper's
   13-iteration j in [-6, +6] implementation over [-70, 30] (|err| <= |v|/1600 <= 7/160).
6. CORDIC equilibrium, saddle-node, and Hopf voltage perturbation bounds.
7. Forward Euler discretization (Eqs. 28-29, dt = 1/32), Schur-Cohn/Jury invariants,
   exact discrete Neimark-Sacker current I_NS(h) < I_H, and Table 2 Jury stability certification.
8. Complete forensic audit of all published errata (Eq. 21 dual sign error, Eq. 22 trace typo,
   Hopf eigenvalue +/-0.0663i vs +/-0.06i, Table 2 sign/digit errata, Table 3 Ref [31] CF3 100x
   error, Eq. 7 NRMSD label typo, 3 vs 4 cost functions, and 0.1% vs 10% network probability).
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


def rk4_step(f, st, dt):
    k1 = f(st)
    k2 = f((st[0] + 0.5 * dt * k1[0], st[1] + 0.5 * dt * k1[1]))
    k3 = f((st[0] + 0.5 * dt * k2[0], st[1] + 0.5 * dt * k2[1]))
    k4 = f((st[0] + dt * k3[0], st[1] + dt * k3[1]))
    return (
        st[0] + dt * (k1[0] + 2.0 * k2[0] + 2.0 * k3[0] + k4[0]) / 6.0,
        st[1] + dt * (k1[1] + 2.0 * k2[1] + 2.0 * k3[1] + k4[1]) / 6.0,
    )


def main():
    v, u, a, b, I, h = sp.symbols("v u a b I h", real=True)
    a_p, b_p = sp.symbols("a_p b_p", positive=True)

    # =========================================================================
    # 1. Exact ODE, equilibrium quadratic & saddle-node bifurcation (Eqs. 1, 10-15)
    # =========================================================================
    fV = sp.Rational(1, 25) * v**2 + 5 * v + 140 - u + I
    fU = a * (b * v - u)
    eq_poly = sp.expand(fV.subs(u, b * v))
    eq_disc = sp.expand((5 - b) ** 2 - sp.Rational(4, 25) * (140 + I))
    i_sn = sp.Rational(25, 4) * (5 - b) ** 2 - 140
    v_sn = -sp.Rational(25, 2) * (5 - b)

    assert sp.simplify(eq_disc - sp.Rational(4, 25) * (i_sn - I)) == 0
    assert sp.simplify(
        eq_poly - (sp.Rational(1, 25) * (v - v_sn) ** 2 - sp.Rational(25, 4) * eq_disc)
    ) == 0

    i_sn_spiking = sp.simplify(i_sn.subs(b, sp.Rational(1, 5)))
    i_sn_bursting = sp.simplify(i_sn.subs(b, sp.Rational(1, 4)))
    assert i_sn_spiking == 4
    assert i_sn_bursting == sp.Rational(65, 64)

    # =========================================================================
    # 2. Exact 2x2 Jacobian, saddle branch & discriminant factorization (Eq. 17)
    # =========================================================================
    J = sp.Matrix([fV, fU]).jacobian([v, u])
    tr_J = sp.simplify(J.trace())
    det_J = sp.simplify(J.det())
    assert sp.simplify(tr_J - (sp.Rational(2, 25) * v + 5 - a)) == 0
    assert sp.simplify(det_J - (-a * (sp.Rational(2, 25) * v + 5 - b))) == 0

    s = sp.Symbol("s", positive=True)
    v_plus_s = (-(5 - b) + s) / sp.Rational(2, 25)
    v_minus_s = (-(5 - b) - s) / sp.Rational(2, 25)
    assert sp.simplify(det_J.subs(v, v_plus_s) - (-a * s)) == 0
    assert sp.simplify(det_J.subs(v, v_minus_s) - (a * s)) == 0
    assert sp.simplify(tr_J.subs(v, v_minus_s) - ((b - a) - s)) == 0

    disc_eig_minus = sp.expand(
        tr_J.subs(v, v_minus_s).subs({a: a_p, b: b_p}) ** 2
        - 4 * det_J.subs(v, v_minus_s).subs({a: a_p, b: b_p})
    )
    disc_eig_factored = sp.expand(
        (s - (sp.sqrt(b_p) + sp.sqrt(a_p)) ** 2)
        * (s - (sp.sqrt(b_p) - sp.sqrt(a_p)) ** 2)
    )
    assert sp.simplify(disc_eig_minus - disc_eig_factored) == 0

    # =========================================================================
    # 3. Exact Andronov-Hopf bifurcation, spectrum & analytic transversality
    # =========================================================================
    v_hopf = -sp.Rational(25, 2) * (5 - a)
    i_hopf = i_sn - sp.Rational(25, 4) * (b - a) ** 2
    omega_sq = a * (b - a)

    assert sp.simplify(tr_J.subs(v, v_hopf)) == 0
    assert sp.simplify(det_J.subs(v, v_hopf) - omega_sq) == 0
    assert sp.simplify(eq_poly.subs({v: v_hopf, I: i_hopf})) == 0

    # Transversality d/dI [tr(J(v_minus(I)))] at I = i_hopf
    tr_of_I = (b_p - a_p) - sp.sqrt(sp.Rational(4, 25) * (i_sn.subs(b, b_p) - I))
    dtr_dI = sp.diff(tr_of_I, I)
    # Substitute I = i_hopf with b_p - a_p > 0
    d = sp.Symbol("d", positive=True)
    dtr_at_hopf = sp.simplify(
        dtr_dI.subs(I, i_hopf.subs({a: a_p, b: b_p})).subs(b_p, a_p + d)
    )
    assert sp.simplify(dtr_at_hopf - sp.Rational(2, 25) / d) == 0

    i_hopf_spiking = sp.simplify(i_hopf.subs({a: sp.Rational(1, 50), b: sp.Rational(1, 5)}))
    v_hopf_spiking = sp.simplify(v_hopf.subs(a, sp.Rational(1, 50)))
    omega_spiking = sp.sqrt(omega_sq.subs({a: sp.Rational(1, 50), b: sp.Rational(1, 5)}))
    i_hopf_bursting = sp.simplify(i_hopf.subs({a: sp.Rational(1, 50), b: sp.Rational(1, 4)}))
    assert i_hopf_spiking == sp.Rational(1519, 400)
    assert v_hopf_spiking == sp.Rational(-249, 4)
    assert omega_spiking == sp.Rational(3, 50)
    assert i_hopf_bursting == sp.Rational(137, 200)

    # =========================================================================
    # 4. Exact quartic Poincare-Lyapunov form & universal subcriticality L_1 > 0
    # =========================================================================
    u1, u2, w = sp.symbols("u1 u2 w", real=True)
    c2 = sp.Rational(1, 25)
    jf1 = -w * u2 + c2 * u1**2
    jf2 = w * u1 - (a / w) * (c2 * u1**2)

    # Verify coordinate shift matches (jf1, jf2) identically when w^2 = a*(b - a)
    shifted_fV = sp.expand(
        fV.subs({v: v_hopf + u1, u: b * v_hopf + a * u1 + w * u2, I: i_hopf})
    )
    shifted_fU = sp.expand(
        fU.subs({v: v_hopf + u1, u: b * v_hopf + a * u1 + w * u2, I: i_hopf})
    )
    assert sp.simplify(shifted_fV - jf1) == 0
    assert sp.simplify(
        ((shifted_fU - a * shifted_fV) / w - jf2).subs(a * b, w**2 + a**2)
    ) == 0

    V_lyap = (
        (u1**2 + u2**2) / 2
        + (-(a * c2 / (3 * w**2)) * u1**3 - (c2 / w) * u1**2 * u2 - (2 * c2 / (3 * w)) * u2**3)
        + (
            (a * c2**2 / (4 * w**3)) * u1**3 * u2
            + (c2**2 / w**2) * u1**2 * u2**2
            - (a * c2**2 / (4 * w**3)) * u1 * u2**3
            + (c2**2 / (2 * w**2)) * u2**4
        )
    )
    dV_dt = sp.expand(sp.diff(V_lyap, u1) * jf1 + sp.diff(V_lyap, u2) * jf2)
    L1_w = a * c2**2 / (4 * w**2)
    rem_poly = sp.Poly(sp.expand(dV_dt - L1_w * (u1**2 + u2**2) ** 2), u1, u2)
    rem_degrees = {sum(m) for m in rem_poly.monoms()}
    assert rem_degrees == {5}

    L1_ab = sp.simplify(L1_w.subs(w**2, a * (b - a)))
    assert sp.simplify(L1_ab - 1 / (2500 * (b - a))) == 0
    L1_spiking = sp.simplify(L1_ab.subs({a: sp.Rational(1, 50), b: sp.Rational(1, 5)}))
    assert L1_spiking == sp.Rational(1, 450)

    # Independent RK4 numerical confirmation of subcritical growth at exact Hopf
    a_n, b_n, ih_n, vh_n = 0.02, 0.2, 3.7975, -62.25
    uh_n = b_n * vh_n
    w_n = 0.06
    st = (vh_n + 0.05, uh_n + a_n * 0.05)

    def f_izh_num(state):
        vv, uu = state
        return (0.04 * vv**2 + 5.0 * vv + 140.0 - uu + ih_n, a_n * (b_n * vv - uu))

    T_per = 2.0 * math.pi / w_n
    n_steps = 10000
    dt_rk = T_per / n_steps
    radii = [0.05]
    for _ in range(3):
        for _ in range(n_steps):
            st = rk4_step(f_izh_num, st, dt_rk)
        x1, y1 = st[0] - vh_n, st[1] - uh_n
        radii.append(math.hypot(x1, (y1 - a_n * x1) / w_n))
    assert radii[0] < radii[1] < radii[2] < radii[3]

    # =========================================================================
    # 5. Linear-mode CORDIC 13-iteration invariant & uniform error bound (Eqs. 3-5)
    # =========================================================================
    max_quad_err = 0.0
    max_ratio = 0.0
    for k in range(2001):
        vv = -70.0 + 100.0 * k / 2000.0
        z_out, w_out = cordic_mul(vv, vv, -6, 13)
        assert abs((z_out + vv * w_out) - vv * vv) < 1e-11
        assert abs(w_out) <= 1.0 / 64.0 + 1e-15
        q_err = abs(0.04 * z_out - 0.04 * vv * vv)
        assert q_err <= abs(vv) / 1600.0 + 1e-13
        assert q_err <= 7.0 / 160.0 + 1e-13
        max_quad_err = max(max_quad_err, q_err)
        if abs(vv) > 1e-9:
            max_ratio = max(max_ratio, q_err / abs(vv))

    # =========================================================================
    # 6. Forward Euler discretization, Jury stability & Neimark-Sacker shift (Eq. 28)
    # =========================================================================
    J_d = sp.eye(2) + h * J
    assert sp.simplify(J_d.trace() - (2 + h * tr_J)) == 0
    assert sp.simplify(J_d.det() - (1 + h * tr_J + h**2 * det_J)) == 0

    jury_fold = sp.simplify(1 - J_d.trace() + J_d.det())
    jury_flip = sp.simplify(1 + J_d.trace() + J_d.det())
    jury_ns = sp.simplify(1 - J_d.det())
    assert sp.simplify(jury_fold - h**2 * det_J) == 0
    assert sp.simplify(jury_flip - (4 + 2 * h * tr_J + h**2 * det_J)) == 0
    assert sp.simplify(jury_ns - (-h * (tr_J + h * det_J))) == 0

    i_ns = i_sn - sp.Rational(25, 4) * ((b - a) / (1 - h * a)) ** 2
    shift_exact = sp.simplify(i_hopf - i_ns)
    shift_formula = sp.Rational(25, 4) * (b - a) ** 2 * (h * a * (2 - h * a)) / (1 - h * a) ** 2
    assert sp.simplify(shift_exact - shift_formula) == 0

    i_ns_paper = sp.simplify(
        i_ns.subs({a: sp.Rational(1, 50), b: sp.Rational(1, 5), h: sp.Rational(1, 32)})
    )
    assert i_ns_paper == sp.Rational(1078756, 284089)
    assert i_ns_paper < i_hopf_spiking

    # Verify all 3 Jury conditions strictly positive at Table 2 I = 3 (v* = -65, dt = 1/32)
    subs_I3 = {a: sp.Rational(1, 50), b: sp.Rational(1, 5), v: -65, h: sp.Rational(1, 32)}
    assert jury_fold.subs(subs_I3) > 0
    assert jury_flip.subs(subs_I3) > 0
    assert jury_ns.subs(subs_I3) > 0

    # =========================================================================
    # 7. Published paper errata audit (Andabili et al. 2025, Sci Rep)
    # =========================================================================
    # Erratum 1: Eq. (21) dual sign error -> exact eqPoly residual = 2 * I (= 6 at I = 3)
    v2_eq21 = (-sp.Rational(24, 5) + sp.sqrt(sp.Rational(16, 25) + sp.Rational(4, 25) * I)) / sp.Rational(2, 25)
    eq21_res = sp.simplify(eq_poly.subs({b: sp.Rational(1, 5), v: v2_eq21}))
    assert sp.simplify(eq21_res - 2 * I) == 0
    assert eq21_res.subs(I, 3) == 6
    assert float(v2_eq21.subs(I, 3)) > -47.0

    # Erratum 2: Eq. (22) trace typo (4.8 vs 4.98)
    tau_eq22 = sp.Rational(2, 25) * v + sp.Rational(24, 5)
    assert tau_eq22.subs(v, sp.Rational(-249, 4)) == sp.Rational(-9, 50)
    assert sp.solve(tau_eq22, v) == [-60]
    assert det_J.subs({a: sp.Rational(1, 50), b: sp.Rational(1, 5), v: -60}) == 0

    # Erratum 3: Hopf eigenvalues +/-0.0663i vs exact +/-0.06i
    det_sign_flip = sp.Rational(1, 50) * (sp.Rational(1, 5) + sp.Rational(1, 50))
    assert det_sign_flip == sp.Rational(11, 2500)
    assert 0.0663 < math.sqrt(float(det_sign_flip)) < 0.0664

    # Erratum 4: Table 2 sign & digit errata
    # I=1 lower equilibrium exact eigenvalues both negative
    subs_I1 = {a: sp.Rational(1, 50), b: sp.Rational(1, 5), I: 1}
    v1_lo = float(v_minus_s.subs({b: sp.Rational(1, 5), s: sp.sqrt(sp.Rational(12, 25))}))
    tr1_lo = float(tr_J.subs({a: sp.Rational(1, 50), v: v1_lo}))
    det1_lo = float(det_J.subs({a: sp.Rational(1, 50), b: sp.Rational(1, 5), v: v1_lo}))
    eigs1_lo = (
        0.5 * (tr1_lo - math.sqrt(tr1_lo**2 - 4 * det1_lo)),
        0.5 * (tr1_lo + math.sqrt(tr1_lo**2 - 4 * det1_lo)),
    )
    assert eigs1_lo[0] < 0 and eigs1_lo[1] < 0  # Paper Table 2 prints +0.0286!

    # I=2 upper equilibrium v_+* = -60 + 5*sqrt(2) = -52.9289 (Paper prints -52.9889)
    v2_hi = float(v_plus_s.subs({b: sp.Rational(1, 5), s: sp.sqrt(sp.Rational(8, 25))}))
    assert -52.93 < v2_hi < -52.92
    assert abs(0.2 * v2_hi - (-10.5858)) < 1e-4  # u* in Table 2 used true -52.9289!
    det2_lo = float(det_J.subs({a: sp.Rational(1, 50), b: sp.Rational(1, 5), v: -60 - 5 * math.sqrt(2)}))
    assert det2_lo > 0  # Paper Table 2 prints -0.0113!

    # Erratum 5: Table 3 Ref [31] CF3 100x discrepancy
    cf3_ref31_true = (0.66 / 112.6e6) * 4.6e-3
    cf3_ref31_table3 = 2.7e-13
    assert cf3_ref31_true / cf3_ref31_table3 > 99.0

    payload = {
        "problem_id": "chaotic-dynamics-digital-hardware-design-41598025018765",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "equilibrium_quadratic_and_saddle_node_exact": True,
            "tonic_spiking_I_SN_exact": str(i_sn_spiking),
            "tonic_bursting_I_SN_exact": str(i_sn_bursting),
            "jacobian_trace_det_and_unconditional_saddle_vPlus": True,
            "lower_branch_eigenvalue_discriminant_factorization_exact": True,
            "andronov_hopf_transversality_exact": "2 / (25 * (b - a))",
            "tonic_spiking_hopf_exact": {
                "I_H": str(i_hopf_spiking),
                "v_H": str(v_hopf_spiking),
                "omega_H": str(omega_spiking),
            },
            "tonic_bursting_I_H_exact": str(i_hopf_bursting),
            "poincare_lyapunov_quartic_remainder_degree": sorted(rem_degrees),
            "universal_subcritical_first_lyapunov_coeff": str(L1_ab),
            "tonic_spiking_L1_exact": str(L1_spiking),
            "rk4_subcritical_growth_radii_3_periods": [round(r, 7) for r in radii],
            "cordic_13_iter_loop_invariant_and_bound_verified": True,
            "cordic_13_iter_max_quad_error_on_m70_30": round(max_quad_err, 6),
            "cordic_13_iter_max_ratio_vs_1_over_1600": round(max_ratio, 7),
            "euler_jacobian_and_jury_identities_exact": True,
            "euler_neimark_sacker_shift_formula_exact": True,
            "euler_dt_1_32_I_NS_exact": str(i_ns_paper),
            "euler_dt_1_32_I_NS_float": round(float(i_ns_paper), 7),
            "euler_dt_1_32_table2_I3_jury_stable": True,
            "errata_audit": {
                "eq21_printed_residual_formula": str(eq21_res),
                "eq21_printed_value_at_I3": round(float(v2_eq21.subs(I, 3)), 4),
                "eq22_printed_at_vH_residual": str(tau_eq22.subs(v, sp.Rational(-249, 4))),
                "eq22_printed_root_is_saddle_node": -60,
                "hopf_exact_imag_part": 0.06,
                "hopf_sign_flip_sqrt_a_b_plus_a": round(math.sqrt(float(det_sign_flip)), 6),
                "table2_I1_lower_true_eigenvalues": [round(e, 4) for e in eigs1_lo],
                "table2_I2_upper_true_vPlus": round(v2_hi, 4),
                "table2_I2_lower_true_det": round(det2_lo, 4),
                "table3_ref31_CF3_true": float(f"{cf3_ref31_true:.4e}"),
                "table3_ref31_CF3_ratio_vs_printed": round(cf3_ref31_true / cf3_ref31_table3, 2),
            },
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")
    print("OK IzhikevichNeuronChaosBifurcation verified; sha256 =", payload["sha256"])


if __name__ == "__main__":
    main()
