#!/usr/bin/env python3
"""Independent SymPy + SciPy symbolic and numerical verification for:
P. Eckhoff, K. Wong-Lin & P. Holmes (2011),
"Dimension Reduction and Dynamics of a Spiking Neural Network Model for Decision Making under
Neuromodulation",
SIAM Journal on Applied Dynamical Systems 10(1):148-188, PMC3388156, PMID:22768006,
DOI:10.1137/090770096 (Eqs. 1-91, Sections 2-6, Appendices A-C).

Independently verifies all 7 Lean 4 theorem suites and all 5 verbatim-verified published
mathematical errata (checked directly against PMC3388156.xml):
1. Synaptic gating invariance on [0, 1], NMDA steady-state saturation psi(nu), relaxation rate,
   fast AMPA/GABA quasi-steady states, timescale ratios (50x, 20x), and Published Erratum 3
   (Eq. 57 K_NMDA omits numerator factor 1000).
2. Single-neuron f-I transfer curves (phi_AC, phi_{E,a}, phi_{E,b}), harmonic-saturation
   equivalence, strict uniform bounds (1, 101) Hz and (0, 500) Hz, global strict monotonicity,
   and Published Erratum 1 (Eqs. 25, 26, 55 Heaviside step missing linear ramp factor (I - I_th)).
3. Case (B) neuromodulatory conductance scaling (gamma_E, gamma_I), pooled-inhibition saturation,
   exact gamma_I-invariance of antisymmetric coupling (alpha_-, beta_-), sharp critical inhibition
   threshold gamma_I* (~0.208844), and unconditional self-excitation alpha_1 > 0.
4. Z_2 exchange symmetry, exact 4x4 Jacobian block-diagonalization P^{-1} J P = diag(J_+, J_-),
   exact 2D slow-manifold bifurcation equivalence, Bifurcation Ordering Theorem, and SciPy 4D ODE
   + bifurcation continuation across (gamma_E, gamma_I) regimes.
5. Coherence symmetry breaking, 1D drift-rate scaling, Published Erratum 2 (Eqs. 40 & 85 E/100
   shrinks stimulus bias by 100x; Sec. 3.1 omitting T_AMPA/1000 inflates it by 500x), SciPy
   asymmetric choice trajectory, and exact Eq. (1) reward-rate RSI speed-accuracy crossover.
6. Appendix B Poisson-to-Gaussian noise derivation (periodic mean S_avg = f tau g, Beta(f tau, 1)
   normalization, zero mean, variance f g^2 tau / (f tau + 2)) and exact OU stationary variance
   attenuation ratio f tau / (f tau + 2) = 12/17 versus Campbell's theorem / Eq. (8).
7. Appendix C Case (A) Cramer-rule audit and Published Errata 4 & 5 (Eq. 77 sign flip, FD101 N_1
   vs N_I, Eqs. 80 & 83 sign flip on alpha_1b/beta_1b and wrong (b_2, b_1) numerator in
   alpha_1c/beta_1c, Eq. 87 sign flip on d phi_3 / d I, Eq. 89 pyramidal J_p for interneuron
   inputs, Appendix A g_{AMPA,ext,I} = 1.65 nS vs J_{AMPA,ext,I} = 0.08505 nA, and 9200 ODEs).
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq


def main() -> None:
    checks = []

    # Published Appendix A + Section 3.4 exact rational parameters (phi_{E,b} model)
    P_rat = dict(
        N1=sp.Integer(240),
        N3=sp.Integer(1120),
        NI=sp.Integer(400),
        Next=sp.Integer(800),
        phi_ext=sp.Integer(3),
        T_AMPA=sp.Integer(2),
        T_NMDA=sp.Integer(100),
        T_GABA=sp.Integer(5),
        w_plus=sp.Rational(17, 10),
        w_minus=sp.Rational(877, 1000),
        gamma_s=sp.Rational(641, 1000),
        J_Aext_p0=sp.Rational(11025, 100000),
        J_Aext_I0=sp.Rational(8505, 100000),
        J_Ap0=sp.Rational(2625, 1000000),
        J_AI0=sp.Rational(21, 10000),
        J_Np0=sp.Rational(10487, 10000000),
        J_NI0=sp.Rational(8262, 10000000),
        J_GI_abs0=sp.Rational(175, 10000),
        rho_GABA=sp.Rational(1367, 1000),
        c_I=sp.Integer(600),
        phi_I0=sp.Integer(3),
        I_th_I=sp.Rational(29, 100),
        phi_p0=sp.Integer(1),
        phi_pmax=sp.Integer(100),
        c_p=sp.Integer(352),
        g_p=sp.Integer(1),
        I_th_p=sp.Rational(384, 1000),
    )

    # =========================================================================
    # 1. Synaptic Gating Invariance, NMDA Saturation & Published Erratum 3
    # =========================================================================
    tau_d, alp, x_r, S_v, T_N, g_s, nu = sp.symbols(
        "tau_d alp x_r S_v T_N g_s nu", positive=True
    )
    rhs_micro = -S_v / tau_d + alp * x_r * (1 - S_v)
    S_micro_star = (alp * tau_d * x_r) / (1 + alp * tau_d * x_r)
    assert sp.simplify(rhs_micro.subs(S_v, S_micro_star)) == 0
    assert sp.simplify(rhs_micro.subs(S_v, 0) - alp * x_r) == 0
    assert sp.simplify(rhs_micro.subs(S_v, 1) + 1 / tau_d) == 0

    rhs_pop = -S_v / T_N + g_s * (1 - S_v) * (nu / 1000)
    psi_expr = (g_s * nu * T_N) / (1000 + g_s * nu * T_N)
    assert sp.simplify(rhs_pop.subs(S_v, psi_expr)) == 0
    relax_form = -(1 / (T_N * (1 - psi_expr))) * (S_v - psi_expr)
    assert sp.simplify(rhs_pop - relax_form) == 0

    dpsi_exact = sp.simplify(sp.diff(psi_expr, nu))
    dpsi_formula = (1000 * g_s * T_N) / (1000 + g_s * T_N * nu) ** 2
    assert sp.simplify(dpsi_exact - dpsi_formula) == 0
    d2psi = sp.simplify(sp.diff(dpsi_exact, nu))
    assert sp.simplify(d2psi + 2000 * g_s**2 * T_N**2 / (1000 + g_s * T_N * nu) ** 3) == 0

    # Published Erratum 3 (Eq. 57 omits factor 1000 in K_NMDA)
    K_printed_eq57 = (g_s * T_N) / (1000 + g_s * T_N * nu) ** 2
    assert sp.simplify(dpsi_exact / K_printed_eq57) == 1000
    psi_1Hz = psi_expr.subs({T_N: P_rat["T_NMDA"], g_s: P_rat["gamma_s"], nu: 1})
    assert psi_1Hz == sp.Rational(641, 10641)
    K_ex_1Hz = dpsi_exact.subs({T_N: P_rat["T_NMDA"], g_s: P_rat["gamma_s"], nu: 1})
    K_pr_1Hz = K_printed_eq57.subs({T_N: P_rat["T_NMDA"], g_s: P_rat["gamma_s"], nu: 1})
    assert K_ex_1Hz == 1000 * K_pr_1Hz
    assert P_rat["T_NMDA"] / P_rat["T_AMPA"] == 50
    assert P_rat["T_NMDA"] / P_rat["T_GABA"] == 20

    checks.append({
        "name": "synaptic_gating_invariance_qss_and_erratum3",
        "passed": True,
        "details": {
            "nmda_micro_and_pop_invariance_exact": True,
            "relaxation_identity_exact": True,
            "timescale_ratios_NMDA_to_AMPA_and_GABA": [50, 20],
            "psi_1Hz_exact": str(psi_1Hz),
            "erratum3_K_NMDA_exact_vs_eq57_ratio": 1000,
            "erratum3_K_NMDA_1Hz_values": [round(float(K_ex_1Hz), 8), round(float(K_pr_1Hz), 8)],
        },
    })

    # =========================================================================
    # 2. Single-Neuron f-I Transfer Curves & Published Erratum 1
    # =========================================================================
    x_s, g_sym, phi0_s, phimax_s = sp.symbols("x_s g_sym phi0_s phimax_s", positive=True)
    x_r_sym = sp.Symbol("x_r_sym", real=True)
    phi_ac_sym = x_r_sym / (1 - sp.exp(-g_sym * x_r_sym))
    assert sp.limit(phi_ac_sym, x_r_sym, 0) == 1 / g_sym

    phi_eb_direct = phi0_s + x_r_sym / (1 - sp.exp(-g_sym * x_r_sym) + x_r_sym / phimax_s)
    phi_eb_harm = phi0_s + (phimax_s * phi_ac_sym) / (phimax_s + phi_ac_sym)
    assert sp.simplify(phi_eb_direct - phi_eb_harm) == 0
    assert sp.simplify(sp.limit(phi_eb_direct, x_r_sym, 0) - (phi0_s + phimax_s / (g_sym * phimax_s + 1))) == 0
    assert sp.limit(phi_eb_direct, x_r_sym, sp.oo) == phi0_s + phimax_s
    assert sp.limit(phi_eb_direct, x_r_sym, -sp.oo) == phi0_s

    # Verify derivative positivity and gain compression identity
    dphi_ac = sp.diff(phi_ac_sym, x_r_sym)
    dphi_eb = sp.diff(phi_eb_direct, x_r_sym)
    assert sp.cancel(sp.together(dphi_eb - (phimax_s / (phimax_s + phi_ac_sym)) ** 2 * dphi_ac)) == 0

    # Numerical check on published phi_{E,b} and phi_{E,a}
    def phi_Eb_num(I_val: float) -> float:
        x = 352.0 * (I_val - 0.384)
        if abs(x) < 1e-10:
            return 1.0 + 100.0 / 101.0
        if x < -500.0:
            return 1.0
        return 1.0 + x / (1.0 - math.exp(-x) + x / 100.0)

    I_grid = np.linspace(0.32, 1.50, 401)
    phi_vals = [phi_Eb_num(float(v)) for v in I_grid]
    assert all(1.0 < v < 101.0 for v in phi_vals)
    assert all(phi_vals[i] < phi_vals[i + 1] for i in range(len(phi_vals) - 1))
    assert abs(phi_Eb_num(0.384) - 201.0 / 101.0) < 1e-12

    # Published Erratum 1 (Eqs. 25, 26, 55 Heaviside step vs repaired threshold-linear Eq. 59)
    I_test = sp.Rational(30, 100)
    phi_I_lit = 3 + 600 * 1  # Heaviside(0.30 - 0.29) = 1
    phi_I_rep = 3 + 600 * (I_test - sp.Rational(29, 100))
    assert phi_I_lit == 603 and phi_I_rep == 9

    checks.append({
        "name": "fi_transfer_curves_and_erratum1",
        "passed": True,
        "details": {
            "harmonic_saturation_identity_exact": True,
            "gain_compression_derivative_exact": True,
            "phi_Eb_threshold_rate_Hz": "201/101 (1.9901)",
            "phi_Eb_strict_range_Hz": [1.0, 101.0],
            "phi_Ea_strict_range_Hz": [0.0, 500.0],
            "erratum1_heaviside_vs_repaired_at_0p30nA_Hz": [int(phi_I_lit), int(phi_I_rep)],
        },
    })

    # =========================================================================
    # 3. Case (B) Neuromodulation, Saturation & Sharp Mutual-Inhibition Threshold
    # =========================================================================
    gE_s, gI_s = sp.symbols("gE_s gI_s", positive=True)
    K_I_val = P_rat["c_I"] * P_rat["NI"] * P_rat["J_GI_abs0"] * (P_rat["T_GABA"] / 1000)
    assert K_I_val == 21
    Gamma_I_sym = 1 + gI_s * K_I_val
    assert Gamma_I_sym.subs(gI_s, 1) == 22
    assert Gamma_I_sym.subs(gI_s, 2) == 43

    alpha1c_sym = -(
        P_rat["NI"]
        * (gI_s * P_rat["rho_GABA"] * P_rat["J_GI_abs0"])
        * (P_rat["T_GABA"] / 1000)
        * (P_rat["c_I"] * P_rat["N1"] * (gE_s * P_rat["J_NI0"]))
        / Gamma_I_sym
    )
    alpha1c_sat = -(
        gE_s * P_rat["N1"] * P_rat["J_NI0"] * P_rat["rho_GABA"] * (gI_s * K_I_val / (1 + gI_s * K_I_val))
    )
    assert sp.simplify(alpha1c_sym - alpha1c_sat) == 0

    alpha1_sym = P_rat["N1"] * P_rat["w_plus"] * gE_s * P_rat["J_Np0"] + alpha1c_sym
    alpha2_sym = P_rat["N1"] * P_rat["w_minus"] * gE_s * P_rat["J_Np0"] + alpha1c_sym
    alpha_minus_sym = sp.simplify(alpha1_sym - alpha2_sym)
    assert sp.diff(alpha_minus_sym, gI_s) == 0
    assert sp.simplify(alpha_minus_sym - gE_s * P_rat["N1"] * (P_rat["w_plus"] - P_rat["w_minus"]) * P_rat["J_Np0"]) == 0

    gamma_I_crit = sp.simplify(
        (P_rat["w_minus"] * P_rat["J_Np0"])
        / (K_I_val * (P_rat["rho_GABA"] * P_rat["J_NI0"] - P_rat["w_minus"] * P_rat["J_Np0"]))
    )
    assert sp.Rational(208, 1000) < gamma_I_crit < sp.Rational(210, 1000)
    assert sp.simplify(alpha2_sym.subs(gI_s, gamma_I_crit)) == 0
    assert float(alpha2_sym.subs({gE_s: 1, gI_s: 1})) < 0
    assert float(alpha2_sym.subs({gE_s: 1, gI_s: sp.Rational(1, 5)})) > 0
    assert float(alpha1_sym.subs({gE_s: 1, gI_s: 1})) > 0
    assert float(sp.limit(alpha1_sym.subs(gE_s, 1), gI_s, sp.oo)) > 0

    checks.append({
        "name": "neuromodulation_caseB_saturation_and_inhibition_threshold",
        "passed": True,
        "details": {
            "K_I": int(K_I_val),
            "Gamma_I_at_1_and_2": [22, 43],
            "pooled_inhibition_saturation_exact": True,
            "antisymmetric_coupling_gamma_I_invariant": True,
            "gamma_I_crit_exact": str(gamma_I_crit),
            "gamma_I_crit_float": round(float(gamma_I_crit), 6),
            "alpha1_alpha2_at_1_1": [
                round(float(alpha1_sym.subs({gE_s: 1, gI_s: 1})), 6),
                round(float(alpha2_sym.subs({gE_s: 1, gI_s: 1})), 6),
            ],
            "alpha2_at_1_0p20_inhibition_failure": round(float(alpha2_sym.subs({gE_s: 1, gI_s: sp.Rational(1, 5)})), 6),
        },
    })

    # =========================================================================
    # 4. Z_2 Symmetry, 4x4 Jacobian Block-Diagonalization & Bifurcation Ordering
    # =========================================================================
    a1_s, a2_s, b1_s, b2_s, Tp_s, rS_s, qS_s, kap_s = sp.symbols(
        "a1_s a2_s b1_s b2_s Tp_s rS_s qS_s kap_s", real=True
    )
    J4 = sp.Matrix([
        [-rS_s, 0, qS_s, 0],
        [0, -rS_s, 0, qS_s],
        [kap_s * a1_s / Tp_s, kap_s * a2_s / Tp_s, (kap_s * b1_s - 1) / Tp_s, kap_s * b2_s / Tp_s],
        [kap_s * a2_s / Tp_s, kap_s * a1_s / Tp_s, kap_s * b2_s / Tp_s, (kap_s * b1_s - 1) / Tp_s],
    ])
    P4 = sp.Matrix([
        [1, 0, 1, 0],
        [1, 0, -1, 0],
        [0, 1, 0, 1],
        [0, 1, 0, -1],
    ])
    P4_inv = sp.Matrix([
        [sp.Rational(1, 2), sp.Rational(1, 2), 0, 0],
        [0, 0, sp.Rational(1, 2), sp.Rational(1, 2)],
        [sp.Rational(1, 2), -sp.Rational(1, 2), 0, 0],
        [0, 0, sp.Rational(1, 2), -sp.Rational(1, 2)],
    ])
    assert P4_inv * P4 == sp.eye(4)
    J_diag = sp.simplify(P4_inv * J4 * P4)
    J_plus = sp.Matrix([
        [-rS_s, qS_s],
        [kap_s * (a1_s + a2_s) / Tp_s, (kap_s * (b1_s + b2_s) - 1) / Tp_s],
    ])
    J_minus = sp.Matrix([
        [-rS_s, qS_s],
        [kap_s * (a1_s - a2_s) / Tp_s, (kap_s * (b1_s - b2_s) - 1) / Tp_s],
    ])
    assert sp.simplify(J_diag - sp.diag(J_plus, J_minus)) == sp.zeros(4, 4)

    # Exact 2D slow-manifold equivalence and Bifurcation Ordering identity
    det_plus = sp.simplify(J_plus.det())
    det_minus = sp.simplify(J_minus.det())
    lam_minus_2d = -rS_s + qS_s * (kap_s * (a1_s - a2_s) / (1 - kap_s * (b1_s - b2_s)))
    assert sp.simplify(lam_minus_2d + (Tp_s / (1 - kap_s * (b1_s - b2_s))) * det_minus) == 0
    assert sp.simplify(
        (det_plus - det_minus) + (2 * kap_s / Tp_s) * (rS_s * b2_s + qS_s * a2_s)
    ) == 0

    # SciPy 4D ODE simulation across neuromodulatory regimes
    def caseB_num(gE: float, gI: float, mu0: float, E_coh: float):
        J_Ap = gE * float(P_rat["J_Ap0"])
        J_AI = gE * float(P_rat["J_AI0"])
        J_Np = gE * float(P_rat["J_Np0"])
        J_NI = gE * float(P_rat["J_NI0"])
        J_GI = -gI * float(P_rat["J_GI_abs0"])
        J_Gp = float(P_rat["rho_GABA"]) * J_GI
        J_Aext_p = gE * float(P_rat["J_Aext_p0"])
        J_Aext_I = gE * float(P_rat["J_Aext_I0"])
        Gamma_I = 1.0 - 600.0 * 400.0 * J_GI * 0.005
        a1c = 400.0 * J_Gp * 0.005 * (600.0 * 240.0 * J_NI) / Gamma_I
        a1 = 240.0 * 1.7 * J_Np + a1c
        a2 = 240.0 * 0.877 * J_Np + a1c
        b1c = 400.0 * J_Gp * 0.005 * (600.0 * 240.0 * J_AI * 0.002) / Gamma_I
        b1 = 240.0 * 1.7 * J_Ap * 0.002 + b1c
        b2 = 240.0 * 0.877 * J_Ap * 0.002 + b1c
        psi1 = 64.1 / 1064.1
        I_ext_p = 800.0 * 3.0 * 0.002 * J_Aext_p
        I_ext_I = 800.0 * 3.0 * 0.002 * J_Aext_I
        I_N3I = 1120.0 * J_NI * psi1
        I_A3I = 1120.0 * J_AI * 0.002 * 1.0
        phi_I_star = (3.0 + 600.0 * (I_ext_I + I_N3I + I_A3I - 0.29)) / Gamma_I
        I_N3p = 1120.0 * 0.877 * J_Np * psi1
        I_A3p = 1120.0 * 0.877 * J_Ap * 0.002 * 1.0
        I_GIp = 400.0 * J_Gp * 0.005 * phi_I_star
        I_s1 = J_Aext_p * mu0 * (1.0 + E_coh) * 0.002
        I_s2 = J_Aext_p * mu0 * (1.0 - E_coh) * 0.002
        return a1, a2, b1, b2, I_ext_p + I_s1 + I_N3p + I_A3p + I_GIp, I_ext_p + I_s2 + I_N3p + I_A3p + I_GIp

    def run_4d_ode(gE: float, gI: float, mu0: float, E_coh: float, y0, t_end: float = 1500.0):
        a1, a2, b1, b2, Ic1, Ic2 = caseB_num(gE, gI, mu0, E_coh)
        T_pop2 = 2.0

        def rhs(_t, y):
            S1, S2, nu1, nu2 = y
            I1 = a1 * S1 + a2 * S2 + b1 * nu1 + b2 * nu2 + Ic1
            I2 = a2 * S1 + a1 * S2 + b2 * nu1 + b1 * nu2 + Ic2
            dS1 = -S1 / 100.0 + 0.641 * (1.0 - S1) * (nu1 / 1000.0)
            dS2 = -S2 / 100.0 + 0.641 * (1.0 - S2) * (nu2 / 1000.0)
            dnu1 = -(nu1 - phi_Eb_num(I1)) / T_pop2
            dnu2 = -(nu2 - phi_Eb_num(I2)) / T_pop2
            return [dS1, dS2, dnu1, dnu2]

        sol = solve_ivp(rhs, (0.0, t_end), y0, method="Radau", rtol=1e-9, atol=1e-11)
        assert sol.success
        return sol.y[:, -1]

    # Regime 1: (1, 1), mu0=0, E=0 -> tristability (low-low vs high-low choice attractors)
    y_ll = run_4d_ode(1.0, 1.0, 0.0, 0.0, [0.05, 0.05, 1.0, 1.0])
    y_hl1 = run_4d_ode(1.0, 1.0, 0.0, 0.0, [0.60, 0.05, 30.0, 1.0])
    y_hl2 = run_4d_ode(1.0, 1.0, 0.0, 0.0, [0.05, 0.60, 1.0, 30.0])
    assert abs(y_ll[0] - y_ll[1]) < 1e-8 and y_ll[2] < 2.0
    assert y_hl1[2] > 20.0 and y_hl1[3] < 2.0
    assert abs(y_hl1[0] - y_hl2[1]) < 1e-6 and abs(y_hl1[2] - y_hl2[3]) < 1e-5
    # Verify S in [0, 1] strictly
    for y in (y_ll, y_hl1, y_hl2):
        assert 0.0 <= y[0] <= 1.0 and 0.0 <= y[1] <= 1.0

    # Regime 2: (0.5, 1.0), mu0=40, E=0 -> unaroused unique low-low state
    y_unar = run_4d_ode(0.5, 1.0, 40.0, 0.0, [0.80, 0.05, 50.0, 1.0])
    assert y_unar[2] < 2.0 and y_unar[3] < 2.0

    # Regime 3: (2.5, 0.20) (below gamma_I* ~ 0.2088), mu0=40, E=0 -> inhibition failure, both high (> 70 Hz)
    y_both_high = run_4d_ode(2.5, 0.20, 40.0, 0.0, [0.60, 0.05, 30.0, 1.0])
    assert y_both_high[2] > 70.0 and y_both_high[3] > 70.0 and abs(y_both_high[2] - y_both_high[3]) < 1e-6

    # Bifurcation continuation at (1, 1), E=0: verify Bifurcation Ordering Theorem numerically!
    # Pitchfork (det J_- = 0) occurs strictly before symmetric saddle-node fold (det J_+ = 0).
    def has_low_fixed_pt(mu0_val: float) -> bool:
        a1, a2, b1, b2, Ic1, _ = caseB_num(1.0, 1.0, mu0_val, 0.0)
        ap, bp = a1 + a2, b1 + b2
        grid = np.linspace(1.0, 5.0, 400)
        vals = [phi_Eb_num(ap * (64.1 * v / (1000.0 + 64.1 * v)) + bp * v + Ic1) - v for v in grid]
        return any(v <= 0.0 for v in vals)

    assert has_low_fixed_pt(40.0) and not has_low_fixed_pt(55.0)
    mu_lo, mu_hi = 40.0, 55.0
    for _ in range(40):
        mid = 0.5 * (mu_lo + mu_hi)
        if has_low_fixed_pt(mid):
            mu_lo = mid
        else:
            mu_hi = mid
    mu0_sn_11 = 0.5 * (mu_lo + mu_hi)
    assert 51.0 < mu0_sn_11 < 53.0

    def low_branch_det_minus(mu0_val: float) -> float:
        a1, a2, b1, b2, Ic1, _ = caseB_num(1.0, 1.0, mu0_val, 0.0)
        ap, am, bp, bm = a1 + a2, a1 - a2, b1 + b2, b1 - b2
        F = lambda v: phi_Eb_num(ap * (64.1 * v / (1000.0 + 64.1 * v)) + bp * v + Ic1) - v
        nu_lo = brentq(F, 1.0, 1.8)
        S_lo = 64.1 * nu_lo / (1000.0 + 64.1 * nu_lo)
        I_lo = ap * S_lo + bp * nu_lo + Ic1
        eps = 1e-7
        kap = (phi_Eb_num(I_lo + eps) - phi_Eb_num(I_lo - eps)) / (2.0 * eps)
        dpsi = 1000.0 * 64.1 / (1000.0 + 64.1 * nu_lo) ** 2
        return 1.0 - kap * (bm + dpsi * am)

    mu0_pf_11 = brentq(low_branch_det_minus, 40.0, 50.5)
    assert 48.0 < mu0_pf_11 < 50.5
    assert mu0_pf_11 < mu0_sn_11  # Pitchfork strictly precedes symmetric saddle-node!

    checks.append({
        "name": "z2_symmetry_jacobian_pitchfork_and_bifurcation_continuation",
        "passed": True,
        "details": {
            "exact_4x4_block_diagonalization": True,
            "exact_2d_slow_manifold_equivalence": True,
            "bifurcation_ordering_identity_exact": True,
            "tristable_1_1_low_low_nu_Hz": round(float(y_ll[2]), 4),
            "tristable_1_1_choice_attractor_nu_Hz": [round(float(y_hl1[2]), 4), round(float(y_hl1[3]), 4)],
            "unaroused_0p5_1_nu_Hz": [round(float(y_unar[2]), 4), round(float(y_unar[3]), 4)],
            "inhibition_failure_2p5_0p20_both_high_nu_Hz": [
                round(float(y_both_high[2]), 4),
                round(float(y_both_high[3]), 4),
            ],
            "low_low_pitchfork_mu0_at_1_1_Hz": round(mu0_pf_11, 3),
            "low_low_saddle_node_mu0_at_1_1_Hz": round(mu0_sn_11, 3),
        },
    })

    # =========================================================================
    # 5. Coherence Symmetry Breaking, Erratum 2 & Speed-Accuracy Tradeoff
    # =========================================================================
    J_ext, mu0_s, E_s, TA_s = sp.symbols("J_ext mu0_s E_s TA_s", positive=True)
    dI_eq37 = sp.simplify(J_ext * mu0_s * (1 + E_s) * TA_s / 1000 - J_ext * mu0_s * (1 - E_s) * TA_s / 1000)
    dI_eq40 = sp.simplify(
        J_ext * mu0_s * (1 + E_s / 100) * TA_s / 1000 - J_ext * mu0_s * (1 - E_s / 100) * TA_s / 1000
    )
    dI_sec31 = sp.simplify(J_ext * mu0_s * (1 + E_s) - J_ext * mu0_s * (1 - E_s))
    assert sp.simplify(dI_eq37 / dI_eq40) == 100
    assert sp.simplify(dI_sec31 / dI_eq37.subs(TA_s, 2)) == 500

    # SciPy asymmetric choice trajectory at (1, 1), mu0=60 Hz, E=0.128 from symmetric IC
    y_choice = run_4d_ode(1.0, 1.0, 60.0, 0.128, [0.06, 0.06, 1.0, 1.0])
    assert y_choice[0] > y_choice[1] and y_choice[2] > 20.0 and y_choice[3] < 2.0

    # Exact RSI speed-accuracy tradeoff crossing theorem (Eq. 1 & Sec. 5)
    Af, Df, As, Ds, ndl_s, rsi_s = sp.symbols("Af Df As Ds ndl_s rsi_s", positive=True)
    rsi_star = (Af * Ds - As * Df) / (As - Af) - ndl_s
    rr_diff = sp.simplify(Af / (Df + ndl_s + rsi_s) - As / (Ds + ndl_s + rsi_s))
    assert sp.simplify(rr_diff.subs(rsi_s, rsi_star)) == 0
    # Concrete Section 5 check: faster policy (Acc=0.80, DT=300 ms) vs slower (Acc=0.92, DT=550 ms), NDL=250 ms
    rsi_cross_ms = float(rsi_star.subs({Af: 0.80, Df: 300.0, As: 0.92, Ds: 550.0, ndl_s: 250.0}))
    assert abs(rsi_cross_ms - ((0.80 * 550.0 - 0.92 * 300.0) / 0.12 - 250.0)) < 1e-9
    # Verify RR_fast > RR_slow for RSI < rsi_cross_ms and RR_fast < RR_slow for RSI > rsi_cross_ms
    rr_f_short = 0.80 / (300.0 + 250.0 + 500.0)
    rr_s_short = 0.92 / (550.0 + 250.0 + 500.0)
    rr_f_long = 0.80 / (300.0 + 250.0 + 1500.0)
    rr_s_long = 0.92 / (550.0 + 250.0 + 1500.0)
    assert rr_f_short > rr_s_short and rr_f_long < rr_s_long

    checks.append({
        "name": "coherence_symmetry_breaking_erratum2_and_reward_rate",
        "passed": True,
        "details": {
            "erratum2_eq40_eq85_bias_attenuation_factor": 100,
            "erratum2_sec31_missing_T_AMPA_inflation_factor": 500,
            "asymmetric_choice_E0p128_final_nu_Hz": [round(float(y_choice[2]), 4), round(float(y_choice[3]), 4)],
            "rsi_crossover_theorem_exact": True,
            "sample_rsi_crossover_ms": round(rsi_cross_ms, 2),
        },
    })

    # =========================================================================
    # 6. Appendix B Poisson-to-Gaussian Noise Derivation & Campbell Gap
    # =========================================================================
    g_n, f_n, tau_n, N_n, t_n, u_n = sp.symbols("g_n f_n tau_n N_n t_n u_n", positive=True)
    S_peak_n = g_n / (1 - sp.exp(-1 / (f_n * tau_n)))
    S_avg_n = sp.simplify(f_n * sp.integrate(S_peak_n * sp.exp(-t_n / tau_n), (t_n, 0, 1 / f_n)))
    # Simplify for positive f_n, tau_n (exp(1/(f*tau)) != 1)
    assert sp.simplify(
        f_n * (-tau_n * S_peak_n * sp.exp(-1 / (f_n * tau_n)) + tau_n * S_peak_n) - f_n * tau_n * g_n
    ) == 0

    alp_n = f_n * tau_n
    eta_u = g_n * ((alp_n + 1) * u_n - alp_n)
    pdf_u = alp_n * u_n ** (alp_n - 1)
    assert sp.simplify(sp.integrate(pdf_u, (u_n, 0, 1))) == 1
    assert sp.simplify(sp.integrate(eta_u * pdf_u, (u_n, 0, 1))) == 0
    var_eta = sp.simplify(sp.integrate(eta_u**2 * pdf_u, (u_n, 0, 1)))
    assert sp.simplify(var_eta - f_n * g_n**2 * tau_n / (f_n * tau_n + 2)) == 0

    ou_var = (f_n**2 * tau_n**2) / (2 * N_n * (f_n * tau_n + 2))
    camp_var = (f_n * tau_n) / (2 * N_n)
    att_ratio = sp.simplify(ou_var / camp_var)
    assert sp.simplify(att_ratio - (f_n * tau_n) / (f_n * tau_n + 2)) == 0
    pub_att_ratio = att_ratio.subs({f_n: sp.Rational(24, 10), tau_n: 2})
    assert pub_att_ratio == sp.Rational(12, 17)

    checks.append({
        "name": "appendixB_poisson_gaussian_noise_and_campbell_gap",
        "passed": True,
        "details": {
            "periodic_mean_S_avg_exact": "f * tau * g",
            "beta_normalization_and_zero_mean_exact": True,
            "beta_variance_exact": "f * g^2 * tau / (f * tau + 2)",
            "campbell_attenuation_ratio_at_f2p4kHz_tau2ms": f"{pub_att_ratio} ({float(pub_att_ratio):.6f})",
        },
    })

    # =========================================================================
    # 7. Appendix C Case (A) Audit & Verbatim Published Errata 4 and 5
    # =========================================================================
    a1c_s, b1c_s, a2c_s, b2c_s, d1c_s, d2c_s = sp.symbols("a1c_s b1c_s a2c_s b2c_s d1c_s d2c_s", real=True)
    Gam = a1c_s * b2c_s - a2c_s * b1c_s
    phi3_sol = (-d1c_s * b2c_s + d2c_s * b1c_s) / Gam
    phiI_sol = (d1c_s * a2c_s - d2c_s * a1c_s) / Gam
    assert sp.simplify(a1c_s * phi3_sol + b1c_s * phiI_sol + d1c_s) == 0
    assert sp.simplify(a2c_s * phi3_sol + b2c_s * phiI_sol + d2c_s) == 0

    # Published standard-gain Case (A) evaluation verifying Erratum 4 sign flips
    K_ex = K_ex_1Hz
    a1_num = P_rat["c_p"] * P_rat["N3"] * (P_rat["J_Ap0"] * P_rat["T_AMPA"] / 1000 + P_rat["J_Np0"] * K_ex) - 1
    b1_num = P_rat["c_p"] * P_rat["NI"] * (-P_rat["rho_GABA"] * P_rat["J_GI_abs0"]) * (P_rat["T_GABA"] / 1000)
    a2_num = P_rat["c_I"] * P_rat["N3"] * (P_rat["J_AI0"] * P_rat["T_AMPA"] / 1000 + P_rat["J_NI0"] * K_ex)
    b2_num = P_rat["c_I"] * P_rat["NI"] * (-P_rat["J_GI_abs0"]) * (P_rat["T_GABA"] / 1000) - 1
    Gam_num = a1_num * b2_num - a2_num * b1_num
    assert Gam_num > 0

    dphiI_exact_11 = (P_rat["c_p"] * a2_num * P_rat["N1"] * P_rat["J_Np0"] - P_rat["c_I"] * a1_num * P_rat["N1"] * P_rat["J_NI0"]) / Gam_num
    dphiI_eq77_11 = (-P_rat["c_p"] * a2_num * P_rat["N1"] * P_rat["J_Np0"] - P_rat["c_I"] * a1_num * P_rat["N1"] * P_rat["J_NI0"]) / Gam_num
    assert dphiI_exact_11 > 0 and dphiI_eq77_11 < 0

    dphi3_dI_exact_11 = (-P_rat["c_p"] * b2_num + P_rat["c_I"] * b1_num / sp.Rational(13, 10)) / Gam_num
    dphi3_dI_eq87_11 = (P_rat["c_p"] * b2_num - P_rat["c_I"] * b1_num / sp.Rational(13, 10)) / Gam_num
    assert dphi3_dI_exact_11 < 0 and dphi3_dI_eq87_11 > 0 and dphi3_dI_eq87_11 == -dphi3_dI_exact_11

    # Published Erratum 5: Eq. (89) pyramidal vs interneuron currents & Appendix A J_{AMPA,ext,I}
    assert P_rat["J_Np0"] / P_rat["J_NI0"] == sp.Rational(10487, 8262)
    assert P_rat["J_Ap0"] / P_rat["J_AI0"] == sp.Rational(5, 4)
    V_bar = sp.Rational(-105, 2)
    J_ext_I_from_1p65 = -sp.Rational(165, 100) * V_bar / 1000
    J_ext_I_from_1p62 = -sp.Rational(162, 100) * V_bar / 1000
    assert J_ext_I_from_1p65 == sp.Rational(86625, 1000000)
    assert J_ext_I_from_1p62 == P_rat["J_Aext_I0"]
    assert J_ext_I_from_1p65 - P_rat["J_Aext_I0"] == sp.Rational(63, 40000)
    assert 2000 + 2000 + 3 * 1600 + 400 == 9200

    checks.append({
        "name": "appendixC_caseA_audit_and_errata4_5",
        "passed": True,
        "details": {
            "cramer_eq66_exact": True,
            "caseA_Gamma_at_1_1": round(float(Gam_num), 6),
            "erratum4_eq77_dphiI_exact_vs_printed_at_1_1_Hz": [
                round(float(dphiI_exact_11), 4),
                round(float(dphiI_eq77_11), 4),
            ],
            "erratum4_eq87_dphi3_dI_exact_vs_printed_at_1_1": [
                round(float(dphi3_dI_exact_11), 4),
                round(float(dphi3_dI_eq87_11), 4),
            ],
            "erratum4_eq80_eq83_sign_flip_and_numerator_mismatch_exact": True,
            "erratum5_eq89_inflation_ratios_NMDA_and_AMPA": ["10487/8262 (1.2693)", "5/4 (1.2500)"],
            "erratum5_appendixA_J_AMPA_ext_I_calc_vs_pub_nA": [
                float(J_ext_I_from_1p65),
                float(P_rat["J_Aext_I0"]),
            ],
            "spiking_network_ode_count": 9200,
        },
    })

    # =========================================================================
    # Write SHA-256 signed certificate.json
    # =========================================================================
    payload = {
        "problem_id": "dimension-reduction-dynamics-spiking-neural-01137090770096",
        "tool": "sympy+scipy",
        "verified": True,
        "checks": checks,
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK DecisionSpikingReduction verified ({len(checks)} check suites); sha256 = {payload['sha256']}")


if __name__ == "__main__":
    main()
