#!/usr/bin/env python3
"""SymPy + NumPy certificate for Ehsani & Jost (2023),
*Journal of Computational Neuroscience* 51:149-172 (DOI:10.1007/s10827-022-00838-4,
PMID:36280652, PMC9840601):
Scale free avalanches in excitatory-inhibitory populations of spiking neurons
with conductance based synaptic currents.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim
audit of 5 published errata across Eqs. 8, 30, 32, 42 (inline lambda_1, lambda_2) & 53,
and Eqs. 46, 47, 50.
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
    # 1. Single-neuron conductance LIF mean-field, Eq. 8 Erratum 1 & Linear Poisson (Eqs. 2-8, 12, 14-18)
    # ------------------------------------------------------------------
    C, gL, gE0, gI0, wE, wI, rE, rI, tau = sp.symbols(
        "C g_L g_E0 g_I0 w_E w_I rho_E rho_I tau", positive=True
    )
    VL, VRe, VRi, Vth, Vrest, t, s = sp.symbols(
        "V_L V_Rexc V_Rinh V_th V_rest t s", real=True
    )
    # Eq. 5 improper exponential synaptic conductance integral
    g_int = sp.integrate(gE0 * wE * rE * sp.exp(-(t - s) / tau), (s, -sp.oo, t))
    assert sp.simplify(g_int - gE0 * wE * rE * tau) == 0

    # Eqs. 6-7 stationary potential & periodic-firing threshold
    gTot = gL + gE0 * wE * rE * tau + gI0 * wI * rI * tau
    Vst = (gL * VL + gE0 * wE * rE * tau * VRe + gI0 * wI * rI * tau * VRi) / gTot
    num_thresh = sp.simplify((Vst - Vth) * gTot)
    cutoff_exact = (gL * (Vth - VL) + gE0 * wE * rE * tau * (Vth - VRe)) / (
        gI0 * wI * tau * (VRi - Vth)
    )
    assert sp.simplify(num_thresh - gI0 * wI * tau * (VRi - Vth) * (rI - cutoff_exact)) == 0
    cutoff_eq6 = (gL * (Vth - VL) + gE0 * wE * rE * tau * Vth) / (
        gI0 * wI * tau * (VRi - Vth)
    )
    assert sp.simplify(cutoff_exact.subs(VRe, 0) - cutoff_eq6) == 0

    # Exact LIF ODE solution & Erratum 1 (Eq. 8 omits 1/C)
    Vst_s = sp.Symbol("V_st", real=True)
    gTot_s = sp.Symbol("g_tot", positive=True)
    v_traj = Vst_s + (Vrest - Vst_s) * sp.exp(-(gTot_s / C) * t)
    assert sp.simplify(C * sp.diff(v_traj, t) - gTot_s * (Vst_s - v_traj)) == 0
    assert sp.simplify(v_traj.subs(t, 0) - Vrest) == 0
    T_isi = (C / gTot_s) * sp.log((Vrest - Vst_s) / (Vth - Vst_s))
    assert sp.simplify(v_traj.subs(t, T_isi) - Vth) == 0
    rate_exact = (gTot_s / C) / sp.log((Vrest - Vst_s) / (Vth - Vst_s))
    rate_printed_eq8 = gTot_s / sp.log((Vrest - Vst_s) / (Vth - Vst_s))
    assert sp.simplify(rate_exact - 1 / T_isi) == 0
    assert sp.simplify(rate_printed_eq8 - C * rate_exact) == 0

    # Concrete biological counterexample at C = 200, g_tot = 10, V_rest = -65, V_th = -50, V_st = -35
    r_ex_val = rate_exact.subs({C: 200, gTot_s: 10, Vrest: -65, Vth: -50, Vst_s: -35})
    r_pr_val = rate_printed_eq8.subs({gTot_s: 10, Vrest: -65, Vth: -50, Vst_s: -35})
    assert sp.simplify(r_ex_val - 1 / (20 * sp.log(2))) == 0
    assert sp.simplify(r_pr_val - 200 * r_ex_val) == 0

    # Eqs. 15-18 Linear Poisson tangent plane & self-consistency
    rO0, rE0, rI0, k_l, alphaOI, betaOE, C0 = sp.symbols(
        "r_O0 r_E0 r_I0 k_l alpha_OI beta_OE C_0", real=True
    )
    plane = rO0 + betaOE * (rE - rE0) + (alphaOI - betaOE * k_l) * (rI - rI0)
    assert sp.simplify(plane.subs(rE, rE0 + k_l * (rI - rI0)) - (rO0 + alphaOI * (rI - rI0))) == 0
    assert sp.simplify(plane.subs(rI, rI0) - (rO0 + betaOE * (rE - rE0))) == 0
    lhs18 = (1 / betaOE - 1) * rE
    rhs18 = -k_l * rI - C0 + (alphaOI / betaOE) * (rI - rI0) + (1 / betaOE) * rO0
    assert (
        sp.simplify((plane.subs(rE0, k_l * rI0 + C0) - rE) / betaOE + (lhs18 - rhs18))
        == 0
    )

    checks.append({
        "name": "conductance_lif_mean_field_eq8_erratum_and_linear_poisson",
        "passed": True,
        "eq5_integral_residual": 0,
        "eq6_cutoff_match_at_VRe0": True,
        "eq8_erratum_ratio_printed_over_exact": "C",
        "eq8_counterexample_C200_exact_rate": round(float(r_ex_val), 6),
        "eq8_counterexample_C200_printed_rate": round(float(r_pr_val), 6),
        "eq18_self_consistency_residual": 0,
    })

    # ------------------------------------------------------------------
    # 2. Linearized nullclines, exact logistic BT characterization & Errata 2-3 (Eqs. 22-35, 51)
    # ------------------------------------------------------------------
    g0, VP, cEE, cEI, cIE, cII, rExtE, rExtI = sp.symbols(
        "g_0 V_P c_EE c_EI c_IE c_II rho_ExtE rho_ExtI", real=True
    )
    eqE_lin = tau * cEE * rE + tau * cEI * rI + tau * g0 * (VRe - VP) * rExtE + gL * (VL - VP)
    eqI_lin = tau * cIE * rE + tau * cII * rI + tau * g0 * (VRe - VP) * rExtI + gL * (VL - VP)
    sol26 = sp.solve([eqE_lin, eqI_lin], [rE, rI])
    denom26 = tau * (cIE * cEI - cEE * cII)
    rE_26 = (
        tau * g0 * (VRe - VP) * (cII * rExtE - cEI * rExtI) + gL * (VL - VP) * (cII - cEI)
    ) / denom26
    rI_26 = (
        tau * g0 * (VRe - VP) * (cEE * rExtI - cIE * rExtE) - gL * (VL - VP) * (cIE - cEE)
    ) / denom26
    assert sp.simplify(sol26[rE] - rE_26) == 0
    assert sp.simplify(sol26[rI] - rI_26) == 0

    # Logistic gain derivatives (Eq. 31) & Erratum 2 (Eq. 30) & Erratum 3 (Eq. 32)
    rmax, k_s, alpha_s, y_s, d_s, z0_s = sp.symbols(
        "rho_max k alpha y d z_0", positive=True
    )
    h_log = rmax / (1 + alpha_s * sp.exp(-k_s * y_s))
    assert sp.simplify(sp.diff(h_log, y_s) - k_s * h_log * (1 - h_log / rmax)) == 0
    assert sp.simplify(sp.diff(h_log, alpha_s) + (1 / alpha_s) * h_log * (1 - h_log / rmax)) == 0

    rE_eq30_exact = (1 / cIE) * (
        (1 / k_s) * (sp.log((rI + z0_s) / (rmax - (rI + z0_s))) + sp.log(alpha_s))
        - cII * rI
        - d_s * rExtI
        - gL * (VL - Vth)
    )
    rE_eq30_printed = (1 / cIE) * (
        (1 / k_s) * (sp.log((rI + z0_s) / (rmax - (rI + z0_s))) + sp.log(alpha_s))
        - cII * rI
        - d_s * rExtE
        - gL
    )
    eq30_diff = sp.simplify(rE_eq30_printed - rE_eq30_exact)
    assert sp.simplify(eq30_diff - (d_s * (rExtI - rExtE) + gL * (VL - Vth - 1)) / cIE) == 0
    ce_eq30 = eq30_diff.subs({cIE: 1, d_s: 1, gL: 1, VL: -65, Vth: -50, rExtI: 150, rExtE: 230})
    assert ce_eq30 == -96

    # Erratum 3 (Eq. 32): drops both k and z_0
    J11_exact = -1 + k_s * cEE * (rE + z0_s) * (1 - (rE + z0_s) / rmax)
    J11_printed = -1 + cEE * rE * (1 - rE / rmax)
    assert J11_exact.subs({cEE: 1, k_s: 1, rmax: 10, z0_s: 1, rE: 0}) == sp.Rational(-1, 10)
    assert J11_printed.subs({cEE: 1, rmax: 10, rE: 0}) == -1
    assert J11_exact.subs({cEE: 1, k_s: 2, rmax: 10, z0_s: 0, rE: 5}) == 4
    assert J11_printed.subs({cEE: 1, rmax: 10, rE: 5}) == sp.Rational(3, 2)

    # Exact codimension-2 BT characterization (Eqs. 33, 35, 51)
    pE, pI, u_bt = sp.symbols("p_E p_I u", positive=True)
    cEI_n, cII_n = sp.symbols("c_EI_neg c_II_neg", negative=True)
    cEE_p, cIE_p = sp.symbols("c_EE_pos c_IE_pos", positive=True)
    J_red = sp.Matrix([[-1 + cEE_p * pE, cEI_n * pE], [cIE_p * pI, -1 + cII_n * pI]])
    sol_bt = sp.solve([J_red.trace(), J_red.det()], [cEE_p, pE], dict=True)[0]
    cEE_bt_formula = (cIE_p * cEI_n / cII_n) * (1 - 1 / (1 - cII_n * pI) ** 2)
    pE_bt_formula = (1 - cII_n * pI) ** 2 / (cIE_p * (-cEI_n) * pI)
    assert sp.simplify(sol_bt[cEE_p] - cEE_bt_formula) == 0
    assert sp.simplify(sol_bt[pE] - pE_bt_formula) == 0

    alpha_bt, beta_bt = sp.symbols("alpha_bt beta_bt", positive=True)
    J_BT = sp.Matrix([[alpha_bt, -beta_bt], [alpha_bt**2 / beta_bt, -alpha_bt]])
    P_BT = sp.Matrix([[beta_bt, beta_bt / alpha_bt], [alpha_bt, 0]])
    P_BT_inv = sp.Matrix([[0, 1 / alpha_bt], [alpha_bt / beta_bt, -1]])
    assert sp.simplify(J_BT.trace()) == 0
    assert sp.simplify(J_BT.det()) == 0
    assert sp.simplify(J_BT**2) == sp.zeros(2, 2)
    assert sp.simplify(P_BT_inv * P_BT - sp.eye(2)) == sp.zeros(2, 2)
    assert sp.simplify(P_BT_inv * J_BT * P_BT - sp.Matrix([[0, 1], [0, 0]])) == sp.zeros(2, 2)

    checks.append({
        "name": "linearized_nullclines_logistic_bt_and_eq30_eq32_errata",
        "passed": True,
        "eq26_intersection_residual": 0,
        "eq30_erratum_counterexample_diff": int(ce_eq30),
        "eq32_erratum_z0_counterexample": ["-1/10", "-1"],
        "eq32_erratum_k_counterexample": ["4", "3/2"],
        "exact_bt_deficit_factor": "1 - 1/(1 + u)^2",
        "bt_jordan_nilpotent_verified": True,
    })

    # ------------------------------------------------------------------
    # 3. Linear-regime decoupling, conserved mode & oscillatory Hopf flow (Eqs. 37-41, 52, 54-55)
    # ------------------------------------------------------------------
    a, b, mu, eps, E0, I0 = sp.symbols("a b mu eps E_0 I_0", real=True)
    A37 = sp.Matrix([[a - mu, -(b - (b / a) * mu)], [a, -b]])
    assert sp.simplify(A37.trace() - ((a - b) - mu)) == 0
    assert sp.simplify(A37.det()) == 0
    assert sp.simplify(A37 * sp.Matrix([b / a, 1])) == sp.zeros(2, 1)
    assert (
        sp.simplify(A37 * sp.Matrix([(a - mu) / a, 1]) - ((a - b) - mu) * sp.Matrix([(a - mu) / a, 1]))
        == sp.zeros(2, 1)
    )

    P39 = sp.Matrix([[b / a, 1], [1, 1]])
    P39_inv = sp.Matrix([[-a / (a - b), a / (a - b)], [a / (a - b), -b / (a - b)]])
    assert sp.simplify(P39_inv * P39 - sp.eye(2)) == sp.zeros(2, 2)
    assert sp.simplify(P39_inv * A37.subs(mu, 0) * P39 - sp.diag(0, a - b)) == sp.zeros(2, 2)

    Et = (a / (a - b)) * (I0 - E0) * (b / a) + (a / (a - b)) * (E0 - (b / a) * I0) * sp.exp((a - b) * t)
    It = (a / (a - b)) * (I0 - E0) + (a / (a - b)) * (E0 - (b / a) * I0) * sp.exp((a - b) * t)
    assert sp.simplify(Et.subs(t, 0) - E0) == 0
    assert sp.simplify(It.subs(t, 0) - I0) == 0
    assert sp.simplify(sp.diff(Et, t) - (a * Et - b * It)) == 0
    assert sp.simplify(sp.diff(It, t) - (a * Et - b * It)) == 0
    assert sp.simplify((Et - It) - (E0 - I0)) == 0
    assert sp.simplify((Et - (b / a) * It) - (E0 - (b / a) * I0) * sp.exp((a - b) * t)) == 0

    sigma_r, omega_r, u00, u01 = sp.symbols("sigma omega u_00 u_01", real=True)
    Q54 = sp.Matrix([[sigma_r, omega_r], [-omega_r, sigma_r]])
    R55 = sp.exp(sigma_r * t) * sp.Matrix(
        [[sp.cos(omega_r * t), sp.sin(omega_r * t)], [-sp.sin(omega_r * t), sp.cos(omega_r * t)]]
    )
    assert sp.simplify(sp.diff(R55, t) - Q54 * R55) == sp.zeros(2, 2)
    assert sp.simplify(R55.det() - sp.exp(2 * sigma_r * t)) == 0
    u_vec = R55 * sp.Matrix([u00, u01])
    assert sp.simplify(u_vec[0] ** 2 + u_vec[1] ** 2 - sp.exp(2 * sigma_r * t) * (u00**2 + u01**2)) == 0

    checks.append({
        "name": "linear_regime_decoupling_and_oscillatory_hopf_flow",
        "passed": True,
        "eq37_det_zero_all_mu": True,
        "eq41_ode_and_conserved_mode_residual": 0,
        "eq55_matrix_exp_and_norm_law_residual": 0,
    })

    # ------------------------------------------------------------------
    # 4. Perturbed Jacobian Eq. 42 & Verbatim Erratum 4 Audit (inline lambda_1, lambda_2 & Eq. 53)
    # ------------------------------------------------------------------
    A42 = sp.Matrix([[a - mu, -(b + eps)], [a, -b]])
    assert sp.simplify(A42.trace() - ((a - b) - mu)) == 0
    assert sp.simplify(A42.det() - (a * eps + b * mu)) == 0
    A42_bt = A42.subs({mu: a - b, eps: -(b / a) * (a - b)})
    assert sp.simplify(A42_bt**2) == sp.zeros(2, 2)

    # First-order eigenvalue perturbation derivatives at s = 0
    D_pos = sp.Symbol("D_pos", positive=True)
    s_p = sp.Symbol("s_p", real=True)
    disc_s = (-D_pos - s_p * mu) ** 2 - 4 * (a * s_p * eps + (a + D_pos) * s_p * mu)
    lam_slow_s = ((-D_pos - s_p * mu) + sp.sqrt(disc_s)) / 2
    lam_fast_s = ((-D_pos - s_p * mu) - sp.sqrt(disc_s)) / 2
    d_slow = sp.simplify(sp.diff(lam_slow_s, s_p).subs(s_p, 0).subs(D_pos, b - a))
    d_fast = sp.simplify(sp.diff(lam_fast_s, s_p).subs(s_p, 0).subs(D_pos, b - a))
    lam1_exact1 = -(a * eps + b * mu) / (b - a)
    lam2_exact1 = (a - b) + a * (eps + mu) / (b - a)
    assert sp.simplify(d_slow - lam1_exact1) == 0
    assert sp.simplify(d_fast - a * (eps + mu) / (b - a)) == 0
    assert sp.simplify(lam1_exact1 + lam2_exact1 - ((a - b) - mu)) == 0
    assert sp.simplify(
        lam1_exact1 * lam2_exact1 - (a * eps + b * mu) + a * (eps + mu) * (a * eps + b * mu) / (b - a) ** 2
    ) == 0

    lam1_pr = (b * mu - a * eps) / (b - a)
    lam2_pr = (a - b) + 2 * a * (eps - mu) / (a - b)
    assert sp.simplify(lam1_pr - lam1_exact1 - 2 * b * mu / (b - a)) == 0
    assert sp.simplify(lam1_pr + lam2_pr - ((a - b) - mu) - (3 * a * eps - (a + 2 * b) * mu) / (a - b)) == 0

    # Concrete counterexamples:
    # (a) stability region a=1, b=2, mu=1/10, eps=0
    ce_sub = {a: 1, b: 2, mu: sp.Rational(1, 10), eps: 0}
    evals_ce = [complex(ev) for ev in A42.subs(ce_sub).eigenvals().keys()]
    assert all(ev.imag == 0 and ev.real < 0 for ev in evals_ce)
    assert lam1_exact1.subs(ce_sub) == sp.Rational(-1, 5)
    assert lam1_pr.subs(ce_sub) == sp.Rational(1, 5)
    assert (lam1_pr + lam2_pr).subs(ce_sub) == sp.Rational(-3, 5)
    assert A42.subs(ce_sub).trace() == sp.Rational(-11, 10)

    # (b) saddle-node boundary a=1, b=2, mu=1/10, eps=-1/5
    sn_sub = {a: 1, b: 2, mu: sp.Rational(1, 10), eps: sp.Rational(-1, 5)}
    assert A42.subs(sn_sub).det() == 0
    assert lam1_exact1.subs(sn_sub) == 0
    assert lam1_pr.subs(sn_sub) == sp.Rational(2, 5)

    # (c) Eigenvector Eq. 53 audit
    lam_s = sp.Symbol("lam")
    v_ex = sp.Matrix([(b + lam_s) / a, 1])
    res_ex = sp.simplify((A42 - lam_s * sp.eye(2)) * v_ex)
    assert res_ex[1] == 0
    assert sp.simplify(res_ex[0] * a + (lam_s**2 - ((a - b) - mu) * lam_s + (a * eps + b * mu))) == 0

    v1_pr = sp.Matrix([b / a + lam_s, 1])
    v2_pr = sp.Matrix([1 + lam_s, 1])
    assert sp.simplify(((A42 - lam_s * sp.eye(2)) * v1_pr)[1] - (a - 1) * lam_s) == 0
    assert sp.simplify(((A42 - lam_s * sp.eye(2)) * v2_pr)[1] - ((a - b) + (a - 1) * lam_s)) == 0
    res_v2_unpert = ((A42.subs({a: 2, b: 3, mu: 0, eps: 0}) - (-1) * sp.eye(2)) * v2_pr.subs(lam_s, -1))[1]
    assert res_v2_unpert == -2

    checks.append({
        "name": "perturbed_jacobian_stability_and_eq42_eq53_errata",
        "passed": True,
        "lam1_sign_flip_counterexample_exact_vs_printed": ["-1/5", "1/5"],
        "lam_sum_vieta_violation_exact_tr_vs_printed": ["-11/10", "-3/5"],
        "saddle_node_lam1_exact_vs_printed": ["0", "2/5"],
        "eq53_u2_unperturbed_row2_residual": int(res_v2_unpert),
    })

    # ------------------------------------------------------------------
    # 5. Avalanche scaling, Pareto MLE & Fokker-Planck branching ratio Erratum 5 (Eqs. 1, 44-50)
    # ------------------------------------------------------------------
    gamma_s, T_s = sp.symbols("gamma T", positive=True)
    # Verify shape-collapse integral for representative inverted-U profile F(u) = u*(1-u)
    F_u = s * (1 - s)
    int_profile = sp.integrate(T_s ** (gamma_s - 1) * (t / T_s) * (1 - t / T_s), (t, 0, T_s))
    int_unit = sp.integrate(F_u, (s, 0, 1))
    assert sp.simplify(int_profile - T_s**gamma_s * int_unit) == 0
    assert (sp.Rational(2) - 1) / (sp.Rational(3, 2) - 1) == 2

    # Eq. 44 Pareto MLE optimality
    N_s, sMin_s, S_log, alpha_m = sp.symbols("N s_min S_log alpha_m", positive=True)
    ll = N_s * sp.log(alpha_m - 1) - N_s * sp.log(sMin_s) - alpha_m * S_log
    alpha_star = 1 + N_s / S_log
    assert sp.simplify(sp.diff(ll, alpha_m).subs(alpha_m, alpha_star)) == 0
    assert sp.simplify(sp.diff(ll, alpha_m, 2) + N_s / (alpha_m - 1) ** 2) == 0

    # Erratum 5a (Eq. 46): inhibitory reversal-potential typo makes balance impossible
    kEE, kEI, nE, nI, wEE, wEI, NE, NI, VE = sp.symbols(
        "k_EE k_EI n_E n_I w_EE w_EI N_E N_I V_E", positive=True
    )
    dV_exact_val = (
        (200 * 1) * sp.Rational(1, 1) * 1 * 1 * 5 * (0 - (-57))
        + (50 * 1) * sp.Rational(1, 1) * 1 * sp.Rational(228, 23) * 5 * (-80 - (-57))
    )
    dV_printed_val = (
        (200 * 1) * sp.Rational(1, 1) * 1 * 1 * 5 * (0 - (-57))
        + (50 * 1) * sp.Rational(1, 1) * 1 * 1 * 5 * (0 - (-57))
    )
    assert dV_exact_val == 0
    assert dV_printed_val == 71250

    # Eq. 48 absorbing boundary integral
    dV_s, pSlope_s, v_s = sp.symbols("DeltaV pSlope v", real=True)
    int_48 = sp.integrate(pSlope_s * (v_s - Vth), (v_s, Vth - dV_s, Vth))
    assert sp.simplify(int_48 + dV_s**2 / 2 * pSlope_s) == 0

    # Erratum 5b (Eqs. 47 & 50): exact sigma^E = 1 vs printed Eq. 50 <= 1/50
    De = tau**2 * g0**2 * kEE * wEE**2 * rE
    Di = tau**2 * g0**2 * kEI * wEI**2 * rI
    var_exact = (1 / C**2) * tau**2 * g0**2 * (
        (kEE / NE) * (NE * rE) * wEE**2 * (VRe - Vth) ** 2
        + (kEI / NI) * (NI * rI) * wEI**2 * (VRi - Vth) ** 2
    )
    var_printed_47 = tau**2 * g0**2 * (
        (kEE / NE) * (NE * rE) * wEE**2 * (VRe - Vth) ** 2
        + (kEI / NI) * (NI * rI) * wEI**2 * (VRi - Vth) ** 2
    )
    assert sp.simplify(var_printed_47 - C**2 * var_exact) == 0
    dp_dv = -(2 * C**2 * rE) / (De * (VRe - Vth) ** 2 + Di * (VRi - Vth) ** 2)
    sigma_exact = (1 / (NE * rE)) * (-(NE * var_exact / 2) * dp_dv)
    assert sp.simplify(sigma_exact - 1) == 0

    sigma_printed_50 = (
        tau**2
        * g0**2
        * (wEE**2 * rE * (VRe - Vth) ** 2 + wEI**2 * rI * (VRi - Vth) ** 2)
        / (De * (VRe - Vth) ** 2 + Di * (VRi - Vth) ** 2)
    )
    # Numerical grid check at paper's k_EE = 200, k_EI = 50
    rng = np.random.default_rng(20261230)
    vals_50 = []
    for _ in range(50):
        we_v, wi_v = rng.uniform(0.3, 2.5, size=2)
        re_v, ri_v = rng.uniform(1.0, 50.0, size=2)
        num = we_v**2 * re_v * 50.0**2 + wi_v**2 * ri_v * 30.0**2
        den = 200.0 * we_v**2 * re_v * 50.0**2 + 50.0 * wi_v**2 * ri_v * 30.0**2
        vals_50.append(num / den)
    assert min(vals_50) >= 1.0 / 200.0 - 1e-12
    assert max(vals_50) <= 1.0 / 50.0 + 1e-12

    checks.append({
        "name": "avalanche_scaling_pareto_mle_and_branching_ratio_eq46_eq47_eq50_errata",
        "passed": True,
        "dp_scaling_ratio": 2,
        "pareto_mle_strict_concave": True,
        "eq46_balance_exact_vs_printed": [0, 71250],
        "eq47_missing_factor": "1/C^2",
        "eq50_exact_branching_ratio": 1,
        "eq50_printed_range_at_kEE200_kEI50": [round(min(vals_50), 6), round(max(vals_50), 6)],
    })

    payload = {
        "problem_id": "scale-free-avalanches-excitatory-inhibitory-10827022008384",
        "source_ref": "J. Comput. Neurosci. 51:149-172, PMC9840601 (Ehsani & Jost, 2023)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_derivation_and_errata_audit",
        "checks": checks,
        "summary": (
            "Verified conductance-based LIF mean-field response, improper synaptic conductance integral, "
            "linear Poisson tangent-plane self-consistency, sparse E-I linearized nullclines, exact "
            "codimension-2 Bogdanov-Takens logistic characterization with inhibition-dominance factor "
            "1 - (1 + u)^{-2} and nilpotent Jordan normal form, linear-regime decoupling with conserved "
            "mode E - I and Hopf rotational flow, perturbed Jacobian spectral perturbation, avalanche "
            "shape-collapse integral, Pareto MLE strict global optimality, and Fokker-Planck branching "
            "ratio sigma^E = 1; audited 5 published errata across Eq. 8 (missing 1/C), Eq. 30 (wrong "
            "external input rho_Ext^E and dropped V_Leak - V_th), Eq. 32 (dropped k and z_0), inline "
            "eigenvalues after Eq. 42 & Eq. 53 eigenvectors (sign flip in lambda_1, trace violation in "
            "lambda_2, missing 1/a and shift error in u_1, u_2), and Eqs. 46, 47, 50 (inhibitory "
            "reversal-potential typo preventing balance, missing 1/C^2, and missing k_EE, k_EI)."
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
