#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:1702.06463 (eLife 6:e28295, 2017):
Predicting non-linear dynamics by stable local learning in a recurrent spiking neural network
(Aditya Gilra & Wulfram Gerstner, 2017).

Symbolically verifies all 5 formalized theorems and numerically simulates:
  1. LIF membrane dynamics, synaptic filter normalization, and verbatim L388 sign erratum.
  2. Compressive vs. expansive auto-encoder loss equivalence, fast-timescale tracking & Jacobian.
  3. FOLLOW Lyapunov function V(eTilde, psi, phi), exact dV/dt <= 0, and uniform stability.
  4. Barbalat convergence eTilde_i(t) -> 0 via direct ODE simulation + L722/L731 missing-tau_s erratum.
  5. Supplementary SGD L833 sign erratum (ascent vs. descent), shifted Lorenz conjugacy, and
     two-link planar arm positive-definite inertia, Coriolis zero-work, and energy balance.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # Check 1: Synaptic kernel ODE & normalization, LIF static rate, L388 erratum
    # ------------------------------------------------------------------
    tau_s, tau_r, tau_m, z, t = sp.symbols("tau_s tau_r tau_m z t", positive=True)
    kappa = sp.exp(-t / tau_s) / tau_s
    assert sp.simplify(tau_s * sp.diff(kappa, t) + kappa) == 0
    assert sp.simplify(sp.integrate(kappa, (t, 0, sp.oo)) - 1) == 0

    V_lif = z * (1 - sp.exp(-t / tau_m))
    assert sp.simplify(tau_m * sp.diff(V_lif, t) + V_lif - z) == 0
    T_isi = -tau_m * sp.log(1 - 1 / z)
    assert sp.simplify(V_lif.subs(t, T_isi) - 1) == 0

    a_true = 1 / (tau_r - tau_m * sp.log(1 - 1 / z))
    a_true_alt = 1 / (tau_r + tau_m * sp.log(z / (z - 1)))
    z_gt1 = sp.Symbol("z_gt1", positive=True)
    assert sp.simplify(
        (a_true - a_true_alt).subs(z, 1 + z_gt1)
    ) == 0

    # Verbatim L388 erratum audit at paper parameters tau_r = 2 ms, tau_m = 20 ms
    tr_val, tm_val = 0.002, 0.020
    z_pole = 1.0 / (1.0 - np.exp(-tr_val / tm_val))
    rate_printed_z2 = 1.0 / (tr_val + tm_val * np.log(1.0 - 1.0 / 2.0))
    rate_true_z2 = 1.0 / (tr_val - tm_val * np.log(1.0 - 1.0 / 2.0))
    rate_printed_z20 = 1.0 / (tr_val + tm_val * np.log(1.0 - 1.0 / 20.0))
    rate_true_z20 = 1.0 / (tr_val - tm_val * np.log(1.0 - 1.0 / 20.0))
    assert rate_printed_z2 < 0.0 < rate_true_z2 < 1.0 / tr_val
    assert rate_printed_z20 > 1.0 / tr_val and 0.0 < rate_true_z20 < 1.0 / tr_val

    checks.append({
        "name": "lif_rate_synaptic_filter_and_L388_erratum",
        "passed": True,
        "synaptic_kernel_integral": 1,
        "L388_pole_z_star": round(float(z_pole), 6),
        "z_2_rate_true_Hz": round(float(rate_true_z2), 4),
        "z_2_rate_printed_L388_Hz": round(float(rate_printed_z2), 4),
        "z_20_rate_true_Hz": round(float(rate_true_z20), 4),
        "z_20_rate_printed_L388_Hz": round(float(rate_printed_z20), 4),
        "refractory_cap_Hz": 500.0,
    })

    # ------------------------------------------------------------------
    # Check 2: Auto-encoder loss equivalence, fast fixed point, Jacobian stability
    # ------------------------------------------------------------------
    c_scale = sp.Symbol("c", real=True)
    r0, r1 = sp.symbols("r0 r1", real=True)
    e00, e01, e10, e11, e20, e21 = sp.symbols("e00 e01 e10 e11 e20 e21", real=True)
    E_mat = sp.Matrix([[e00, e01], [e10, e11], [e20, e21]])
    r_vec = sp.Matrix([r0, r1])
    L_comp = sp.expand((E_mat * r_vec).dot(E_mat * r_vec))
    G = E_mat.T * E_mat
    L_decomp = sp.expand(G[0, 0] * r0**2 + G[1, 1] * r1**2 + 2 * G[0, 1] * r0 * r1)
    assert sp.simplify(L_comp - L_decomp) == 0

    k_sym, xi_sym, y_star, drive = sp.symbols("k xi y_star drive", real=True)
    k_eff = k_sym * (1 + xi_sym)
    y_dag = (k_eff / (k_eff + 1)) * y_star + (1 / (k_eff + 1)) * drive
    assert sp.simplify(-y_dag + drive + k_eff * (y_star - y_dag)) == 0
    assert sp.simplify((y_dag - y_star) - (drive - y_star) / (k_eff + 1)) == 0

    # Numerical check of diagonal dominance bound for N=4 fast Jacobian
    rng = np.random.default_rng(42)
    N_j = 4
    B2_val = 0.5
    k_val = 5.0  # k + 1 = 6 > N * B2 = 2
    A_num = rng.uniform(-B2_val, B2_val, size=(N_j, N_j))
    J_num = -(k_val + 1.0) * np.eye(N_j) + A_num
    eigs_real = np.real(np.linalg.eigvals(J_num))
    sym_eigs = np.linalg.eigvalsh(0.5 * (J_num + J_num.T))
    margin = (k_val + 1.0) - N_j * B2_val
    assert np.all(sym_eigs <= -margin + 1e-12)
    assert np.all(eigs_real <= -margin + 1e-12)

    checks.append({
        "name": "autoencoder_equivalence_fast_fixed_point_and_jacobian",
        "passed": True,
        "loss_decomposition_residual": 0,
        "fixed_point_residual": 0,
        "jacobian_max_sym_eig": round(float(np.max(sym_eigs)), 6),
        "jacobian_bound": round(-float(margin), 6),
    })

    # ------------------------------------------------------------------
    # Check 3: FOLLOW Lyapunov function, exact dV/dt cancellation, uniform stability
    # ------------------------------------------------------------------
    eta1, eta2, k_p = sp.symbols("eta1 eta2 k_p", positive=True)
    e1, e2 = sp.symbols("e1 e2", real=True)
    p11, p12, p21, p22 = sp.symbols("p11 p12 p21 p22", real=True)
    f11, f21 = sp.symbols("f11 f21", real=True)
    r_1, r_2, rff_1 = sp.symbols("r_1 r_2 rff_1", real=True)

    V_sym = (
        sp.Rational(1, 2) * (e1**2 + e2**2)
        + sp.Rational(1, 2) / eta1 * (p11**2 + p12**2 + p21**2 + p22**2)
        + sp.Rational(1, 2) / eta2 * (f11**2 + f21**2)
    )
    de1 = -(p11 * r_1 + p12 * r_2) - f11 * rff_1 - (k_p + 1) / tau_s * e1
    de2 = -(p21 * r_1 + p22 * r_2) - f21 * rff_1 - (k_p + 1) / tau_s * e2
    dp11, dp12 = eta1 * e1 * r_1, eta1 * e1 * r_2
    dp21, dp22 = eta1 * e2 * r_1, eta1 * e2 * r_2
    df11, df21 = eta2 * e1 * rff_1, eta2 * e2 * rff_1

    dV_sym = (
        sp.diff(V_sym, e1) * de1
        + sp.diff(V_sym, e2) * de2
        + sp.diff(V_sym, p11) * dp11
        + sp.diff(V_sym, p12) * dp12
        + sp.diff(V_sym, p21) * dp21
        + sp.diff(V_sym, p22) * dp22
        + sp.diff(V_sym, f11) * df11
        + sp.diff(V_sym, f21) * df21
    )
    dV_expected = -(k_p + 1) / tau_s * (e1**2 + e2**2)
    assert sp.simplify(dV_sym - dV_expected) == 0

    checks.append({
        "name": "lyapunov_function_exact_follow_derivative",
        "passed": True,
        "dV_dt_residual": 0,
        "dV_dt_formula": "-(k + 1)/tau_s * sum_i eTilde_i^2",
    })

    # ------------------------------------------------------------------
    # Check 4: Barbalat convergence & direct ODE simulation verifying L731 missing-tau_s erratum
    # ------------------------------------------------------------------
    V0_s, Vinf_s = sp.symbols("V0 Vinf", real=True)
    I_true_sym = (tau_s / (k_p + 1)) * (V0_s - Vinf_s)
    I_printed_sym = (1 / (k_p + 1)) * (V0_s - Vinf_s)
    assert sp.simplify(I_printed_sym - I_true_sym - ((1 - tau_s) / (k_p + 1)) * (V0_s - Vinf_s)) == 0
    assert sp.simplify(I_printed_sym / I_true_sym.subs(tau_s, sp.Rational(2, 100)) - 50) == 0

    # RK4 integration of a concrete 2-neuron FOLLOW error+weight ODE with tau_s = 0.02 s
    tau_s_num = 0.02
    k_num = 10.0
    eta1_num = 2.0
    eta2_num = 1.5
    dt = 1e-4
    n_steps = 50000  # T = 5.0 s

    # State: [e (2), psi (2x2), phi (2x1)]
    e_cur = np.array([0.8, -0.6], dtype=float)
    psi_cur = np.array([[0.5, -0.3], [0.4, 0.7]], dtype=float)
    phi_cur = np.array([[0.6], [-0.5]], dtype=float)

    def V_eval(ev, pv, fv):
        return (
            0.5 * float(np.sum(ev**2))
            + 0.5 / eta1_num * float(np.sum(pv**2))
            + 0.5 / eta2_num * float(np.sum(fv**2))
        )

    def rhs(tt, ev, pv, fv):
        r_v = np.array([1.0 + 0.5 * np.sin(2.0 * tt), 1.0 + 0.5 * np.cos(3.0 * tt)])
        rff_v = np.array([0.8 * np.sin(1.7 * tt + 0.3)])
        de = -(pv @ r_v) - (fv @ rff_v) - ((k_num + 1.0) / tau_s_num) * ev
        dp = eta1_num * np.outer(ev, r_v)
        df = eta2_num * np.outer(ev, rff_v)
        dl2 = float(np.sum(ev**2))
        return de, dp, df, dl2

    V0_num = V_eval(e_cur, psi_cur, phi_cur)
    l2_accum = 0.0
    V_prev = V0_num
    monotone_ok = True
    t_cur = 0.0
    for _ in range(n_steps):
        de1, dp1, df1, dl1 = rhs(t_cur, e_cur, psi_cur, phi_cur)
        de2, dp2, df2, dl2 = rhs(
            t_cur + 0.5 * dt,
            e_cur + 0.5 * dt * de1,
            psi_cur + 0.5 * dt * dp1,
            phi_cur + 0.5 * dt * df1,
        )
        de3, dp3, df3, dl3 = rhs(
            t_cur + 0.5 * dt,
            e_cur + 0.5 * dt * de2,
            psi_cur + 0.5 * dt * dp2,
            phi_cur + 0.5 * dt * df2,
        )
        de4, dp4, df4, dl4 = rhs(
            t_cur + dt,
            e_cur + dt * de3,
            psi_cur + dt * dp3,
            phi_cur + dt * df3,
        )
        e_cur = e_cur + (dt / 6.0) * (de1 + 2.0 * de2 + 2.0 * de3 + de4)
        psi_cur = psi_cur + (dt / 6.0) * (dp1 + 2.0 * dp2 + 2.0 * dp3 + dp4)
        phi_cur = phi_cur + (dt / 6.0) * (df1 + 2.0 * df2 + 2.0 * df3 + df4)
        l2_accum += (dt / 6.0) * (dl1 + 2.0 * dl2 + 2.0 * dl3 + dl4)
        t_cur += dt
        V_now = V_eval(e_cur, psi_cur, phi_cur)
        if V_now > V_prev + 1e-12:
            monotone_ok = False
        V_prev = V_now

    VT_num = V_prev
    I_true_num = (tau_s_num / (k_num + 1.0)) * (V0_num - VT_num)
    I_printed_num = (1.0 / (k_num + 1.0)) * (V0_num - VT_num)
    rel_err_true = abs(l2_accum - I_true_num) / I_true_num
    ratio_printed_to_sim = I_printed_num / l2_accum
    assert monotone_ok
    assert rel_err_true < 1e-6, f"Unexpected RK4 L2 mismatch: {rel_err_true}"
    assert abs(ratio_printed_to_sim - 50.0) < 1e-4
    assert float(np.linalg.norm(e_cur)) < 1e-2

    checks.append({
        "name": "barbalat_convergence_and_L731_missing_tau_s_erratum",
        "passed": True,
        "V_monotone_nonincreasing": monotone_ok,
        "final_error_norm": round(float(np.linalg.norm(e_cur)), 6),
        "simulated_L2_integral": round(l2_accum, 6),
        "true_formula_L2_integral": round(I_true_num, 6),
        "printed_L731_integral": round(I_printed_num, 6),
        "relative_error_vs_true": round(rel_err_true, 6),
        "printed_L731_overestimate_factor": round(ratio_printed_to_sim, 4),
    })

    # ------------------------------------------------------------------
    # Check 5: Supplementary SGD L833 sign erratum, shifted Lorenz, two-link planar arm
    # ------------------------------------------------------------------
    eta_s, y1, y2, a1, a2, w11, w12, w21, w22 = sp.symbols(
        "eta_s y1 y2 a1 a2 w11 w12 w21 w22", real=True
    )
    err1 = y1 - (w11 * a1 + w12 * a2)
    err2 = y2 - (w21 * a1 + w22 * a2)
    L_sgd = err1**2 + err2**2
    dL_descent = (
        sp.diff(L_sgd, w11) * (eta_s * err1 * a1)
        + sp.diff(L_sgd, w12) * (eta_s * err1 * a2)
        + sp.diff(L_sgd, w21) * (eta_s * err2 * a1)
        + sp.diff(L_sgd, w22) * (eta_s * err2 * a2)
    )
    dL_printed_L833 = (
        sp.diff(L_sgd, w11) * (-eta_s * err1 * a1)
        + sp.diff(L_sgd, w12) * (-eta_s * err1 * a2)
        + sp.diff(L_sgd, w21) * (-eta_s * err2 * a1)
        + sp.diff(L_sgd, w22) * (-eta_s * err2 * a2)
    )
    sq_sum = (err1 * a1) ** 2 + (err1 * a2) ** 2 + (err2 * a1) ** 2 + (err2 * a2) ** 2
    assert sp.simplify(dL_descent + 2 * eta_s * sq_sum) == 0
    assert sp.simplify(dL_printed_L833 - 2 * eta_s * sq_sum) == 0

    # Shifted Lorenz conjugacy (L448-L454)
    x1, x2, x3 = sp.symbols("x1 x2 x3", real=True)
    F_classic = sp.Matrix([10 * (x2 - x1), x1 * (28 - x3) - x2, x1 * x2 - sp.Rational(8, 3) * x3])
    F_paper = sp.Matrix([10 * (x2 - x1), -x1 * x3 - x2, x1 * x2 - sp.Rational(8, 3) * (x3 + 28)])
    assert sp.simplify(F_paper.subs(x3, x3 - 28) - F_classic) == sp.zeros(3, 1)
    div_lorenz = sp.diff(F_paper[0], x1) + sp.diff(F_paper[1], x2) + sp.diff(F_paper[2], x3)
    assert sp.simplify(div_lorenz + sp.Rational(41, 3)) == 0

    # Two-link planar arm under gravity (L483-L532)
    m1, m2, l1, s1, s2, I1, I2, g_acc = sp.symbols("m1 m2 l1 s1 s2 I1 I2 g", positive=True)
    th1, th2, om1, om2 = sp.symbols("th1 th2 om1 om2", real=True)
    d1 = I1 + I2 + m2 * l1**2
    d2 = m2 * l1 * s2
    d3 = I2
    M_arm = sp.Matrix([
        [d1 + 2 * d2 * sp.cos(th2) + m1 * s1**2 + m2 * s2**2, d3 + d2 * sp.cos(th2) + m2 * s2**2],
        [d3 + d2 * sp.cos(th2) + m2 * s2**2, d3 + m2 * s2**2],
    ])
    det_expected = (I1 + m1 * s1**2 + m2 * l1**2) * (I2 + m2 * s2**2) - (m2 * l1 * s2 * sp.cos(th2)) ** 2
    assert sp.simplify(M_arm.det() - det_expected) == 0

    M_dot = sp.diff(M_arm, th2) * om2
    C_arm = sp.Matrix([-om2 * (2 * om1 + om2) * d2 * sp.sin(th2), om1**2 * d2 * sp.sin(th2)])
    om_vec = sp.Matrix([om1, om2])
    coriolis_work_diff = sp.simplify(sp.Rational(1, 2) * (om_vec.T * M_dot * om_vec)[0] - (om_vec.T * C_arm)[0])
    assert coriolis_work_diff == 0

    D_arm = sp.Matrix([
        (m1 * s1 + m2 * l1) * sp.sin(th1) + m2 * s2 * sp.sin(th1 + th2),
        m2 * s2 * sp.sin(th1 + th2),
    ])
    U_arm = -g_acc * ((m1 * s1 + m2 * l1) * sp.cos(th1) + m2 * s2 * sp.cos(th1 + th2))
    grad_U = sp.Matrix([sp.diff(U_arm, th1), sp.diff(U_arm, th2)])
    assert sp.simplify(grad_U - g_acc * D_arm) == sp.zeros(2, 1)

    B_li = sp.Matrix([[sp.Rational(1, 20), sp.Rational(1, 40)], [sp.Rational(1, 40), sp.Rational(1, 20)]])
    assert B_li.det() == sp.Rational(3, 1600)
    assert sp.simplify((om_vec.T * B_li * om_vec)[0] - sp.Rational(1, 40) * ((om1 + om2) ** 2 + om1**2 + om2**2)) == 0

    # Li (2006) human arm parameter numerical minimum determinant over theta2 in [0, 2*pi]
    li_subs = {m1: 1.4, m2: 1.1, l1: 0.3, s1: 0.11, s2: 0.16, I1: 0.025, I2: 0.045}
    det_li_min = float(det_expected.subs({**li_subs, th2: 0}))
    assert det_li_min > 0.0

    checks.append({
        "name": "sgd_L833_erratum_lorenz_and_twolink_arm_passivity",
        "passed": True,
        "sgd_L825_dL_dt": "-2 * eta * sum (eps_j * a_i)^2 <= 0",
        "sgd_L833_printed_dL_dt": "+2 * eta * sum (eps_j * a_i)^2 >= 0 (ascent erratum)",
        "lorenz_conjugacy_residual": 0,
        "lorenz_divergence": "-41/3",
        "arm_coriolis_work_residual": 0,
        "arm_gravity_gradient_residual": 0,
        "arm_Li2006_min_det_M": round(det_li_min, 6),
    })

    payload = {
        "problem_id": "predicting-non-linear-dynamics-stable-170206463",
        "source_ref": "arXiv:1702.06463 / eLife 6:e28295 (Gilra & Gerstner, 2017)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_rk4_verification",
        "checks": checks,
        "summary": (
            "Verified exponential synaptic kernel, exact LIF firing rate, compressive-vs-expansive "
            "auto-encoder loss equivalence, fast-timescale tracking and Jacobian stability, FOLLOW "
            "Lyapunov stability dV/dt = -(k+1)/tau_s * sum eTilde_i^2 <= 0, Barbalat convergence "
            "eTilde_i(t) -> 0 via RK4 simulation, shifted Lorenz conjugacy, and two-link planar arm "
            "passivity, while formally auditing 3 verbatim published errata: (1) L388 static LIF rate "
            "sign error yielding negative rates below z* = 10.5083 and violating the 500 Hz refractory "
            "cap above z*; (2) L722/L731 missing tau_s factor in dV/dt and the L2 integral (50x "
            "overestimate at tau_s = 0.02 s); (3) L833 Supplementary SGD sign error flipping descent "
            "into strict gradient ascent."
        ),
    }
    payload["sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, indent=2).encode()
    ).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
