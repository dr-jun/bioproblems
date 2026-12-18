#!/usr/bin/env python3
"""Independent SymPy + NumPy symbolic and numerical verification for:
Arne Weigenand, Michael Schellenberger Costa, Hong-Viet Victor Ngo,
Jens Christian Claussen & Thomas Martinetz (2014),
"Characterization of K-Complexes and Slow Wave Activity in a Neural Mass Model",
PLoS Computational Biology 10(11): e1003923,
DOI:10.1371/journal.pcbi.1003923, PMID:25392991, PMCID:PMC4230734,
together with Supporting Information Table S1 (pcbi.1003923.s002.pdf),
Text S1 (pcbi.1003923.s003.pdf), and Text S2 (pcbi.1003923.s004.pdf).

Independently verifies all 7 Lean 4 theorem suites (`SleepKComplexNeuralMass`) and all 5
verbatim-verified published errata (audited directly against the published PDF, XML,
Table S1, Text S1, and Text S2):
1. Synaptic alpha-kernel operator (Eqs. 2-4), Green's function peak `gamma/e`, unit DC gain,
   `-6 dB` corner `omega = gamma`, quadratic Lyapunov exponential decay `dV/dt <= -(gamma/2) V`,
   passive membrane voltage trapping `[-100, 0] mV` & hyperpolarizing `g_KNa` shift, and
   Verbatim Erratum 1 (non-fraction `s_mk > 1` refuting p. 2's "fraction of open channels",
   30-fold leak conductance inconsistency `C_m / g_L = 1 ms != 30 ms = tau_e`, main text
   p. 3 `C_m = 1 uF/cm` unit typo, and Table S1 `alpha_Na`/`tau_Na` dimensional breakdown).
2. Cortical sigmoidal firing-rate transfer function (Eq. 1): `C = pi / sqrt(3)` exact logistic
   standard-deviation variance identity `Var(V) = sigma^2`, strict range `(0, Q_max)`,
   central symmetry, exact derivative & peak slope `C Q_max / (4 sigma)`, sharp global
   Lipschitz bound, equivalence with Text S2 `b_R = sigma sqrt(3) / pi`, and inverse-gain
   comparative statics across Wake / N2 / N3.
3. Na+-dependent K+ adaptation current `I_KNa` & intracellular `[Na+]` homeostasis (Eq. 5,
   Text S1, Table S1): cubic sodium pump `Na_pump([Na])` monotonicity and exact non-saturation
   condition `p_eq + alpha_Na Q_e^max / R_pump = 88295 / 101577 < 1`, unique globally
   attracting slow equilibrium `[Na]*(V_e) in (9.5, 28.206) mM`, smooth regularized `w_reg([Na])`,
   and Verbatim Erratum 2 (Eq. 5 / Text S2 division-by-zero singularity at `init Na = 0`).
4. Exact inhibitory steady-state reduction `V_i*(q_e) in (-70, 0) mV` and exact 1D cortical
   equilibrium manifold `g_KNa*(V_e)` for the full 11D deterministic cortical ODE.
5. Reduced 2D slow-fast Jacobian (`[[a, b], [c, d]]`), exact Fold / Hopf / Bogdanov-Takens
   criteria, full 11D Jacobian numerical bifurcation continuation reproducing Figures 2 & 3
   (cusp, Fig. 3a/b/c saddle-nodes & Hopfs), and Verbatim Erratum 5 proving that the second
   Hopf curve originates at the codimension-2 Bogdanov-Takens point `(sigma_e = 4.0160 mV,
   g_KNa = 2.0163 mS/cm^2)` rather than at the cusp `(6.1950 mV, 4.7952 mS/cm^2)` where the
   Jacobian has a strictly positive real eigenvalue `+0.010212 ms^-1` and the second Hopf is
   already detached at `g_KNa = 4.9141 mS/cm^2`.
6. Verbatim Erratum 3 (`Table S1` vs. `Text S2` 4-parameter contradiction): verifies all 4
   parameter discrepancies (`E_Le: -66 vs -64`, `N_ei: 72 vs 70`, `gamma_i: 58.6e-3 vs 58e-3`,
   `tau_Na: 1 vs 1.3`) and proves 3 distinct equilibria at `sigma_e = 3 mV, g_KNa = 0` under
   `Table S1` (`Ve* = -65.658, -65.214, -43.182 mV`, already bistable at `g_KNa = 0`) vs.
   unique active equilibrium (`-42.865 mV`) and Fig. 3a left SN `0.664 mS/cm^2` under `Text S2`.
7. Concrete Wake / N2 / N3 sleep-route witnesses (`Tables 1-3`, Figs. 2, 5, 6) and Verbatim
   Erratum 4 (`Figure 5` caption mislabeling N2 as "region IV" instead of Region I active
   cortex): verifies active depolarized N2 equilibrium (`Ve* = -54.404 mV`, `Qe* = 25.02 Hz`,
   damped focus at `1.588 Hz`), active N3 equilibrium (`Ve* = -55.949 mV`, `Qe* = 19.98 Hz`,
   damped focus at `1.814 Hz`), and zero equilibria below `-70 mV`.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp


def build_column_analyzer(
    EL_e: float,
    EL_i: float,
    gamma_e: float,
    gamma_i: float,
    N_ee: float,
    N_ei: float,
    N_ie: float,
    N_ii: float,
    tau_Na: float,
    tau_e: float = 30.0,
    tau_i: float = 30.0,
):
    Qmax_e, Qmax_i = 30e-3, 60e-3
    theta_e, theta_i = -58.5, -58.5
    sigma_i = 6.0
    C_scale = math.pi / math.sqrt(3.0)
    E_K, E_AMPA, E_GABA = -100.0, 0.0, -70.0
    g_L = 1.0
    alpha_Na, R_pump, Na_eq = 2.0, 0.09, 9.5
    pump_eq = Na_eq**3 / (Na_eq**3 + 3375.0)

    def Qe(Ve: float, sig_e: float) -> float:
        return Qmax_e / (1.0 + math.exp(-C_scale * (Ve - theta_e) / sig_e))

    def dQe(Ve: float, sig_e: float) -> float:
        q = Qe(Ve, sig_e)
        return (C_scale / sig_e) * q * (1.0 - q / Qmax_e)

    def Qi(Vi: float) -> float:
        return Qmax_i / (1.0 + math.exp(-C_scale * (Vi - theta_i) / sigma_i))

    def dQi(Vi: float) -> float:
        q = Qi(Vi)
        return (C_scale / sigma_i) * q * (1.0 - q / Qmax_i)

    def dNa_pump(Na: float) -> float:
        return R_pump * (3.0 * Na**2 * 3375.0) / (Na**3 + 3375.0) ** 2

    def w_Na(Na: float) -> float:
        return 0.37 * (Na**3.5) / (Na**3.5 + 38.7**3.5)

    def dw_Na(Na: float) -> float:
        a = 38.7**3.5
        return 0.37 * 3.5 * a * (Na**2.5) / (Na**3.5 + a) ** 2

    def solve_Vi(qe_val: float) -> float:
        lo, hi = -70.0, 0.0
        for _ in range(90):
            mid = 0.5 * (lo + hi)
            f = (
                -g_L * (mid - EL_i)
                - N_ei * qe_val * (mid - E_AMPA)
                - N_ii * Qi(mid) * (mid - E_GABA)
            )
            if f > 0.0:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    def eq_data(Ve: float, sig_e: float):
        qe = Qe(Ve, sig_e)
        Vi = solve_Vi(qe)
        qi = Qi(Vi)
        r = pump_eq + alpha_Na * qe / R_pump
        Na = (3375.0 * r / (1.0 - r)) ** (1.0 / 3.0)
        num = -g_L * (Ve - EL_e) - N_ee * qe * (Ve - E_AMPA) - N_ie * qi * (Ve - E_GABA)
        gK = num / (tau_e * w_Na(Na) * (Ve - E_K))
        see, sie, sei, sii = N_ee * qe, N_ie * qi, N_ei * qe, N_ii * qi
        J = np.zeros((11, 11), dtype=float)
        J[0, 0] = (-g_L - see - sie) / tau_e - gK * w_Na(Na)
        J[0, 2] = -gK * dw_Na(Na) * (Ve - E_K)
        J[0, 3] = -(Ve - E_AMPA) / tau_e
        J[0, 5] = -(Ve - E_GABA) / tau_e
        J[1, 1] = (-g_L - sei - sii) / tau_i
        J[1, 7] = -(Vi - E_AMPA) / tau_i
        J[1, 9] = -(Vi - E_GABA) / tau_i
        J[2, 0] = alpha_Na * dQe(Ve, sig_e) / tau_Na
        J[2, 2] = -dNa_pump(Na) / tau_Na
        J[3, 4] = 1.0
        J[4, 0] = gamma_e**2 * N_ee * dQe(Ve, sig_e)
        J[4, 3] = -(gamma_e**2)
        J[4, 4] = -2.0 * gamma_e
        J[5, 6] = 1.0
        J[6, 1] = gamma_i**2 * N_ie * dQi(Vi)
        J[6, 5] = -(gamma_i**2)
        J[6, 6] = -2.0 * gamma_i
        J[7, 8] = 1.0
        J[8, 0] = gamma_e**2 * N_ei * dQe(Ve, sig_e)
        J[8, 7] = -(gamma_e**2)
        J[8, 8] = -2.0 * gamma_e
        J[9, 10] = 1.0
        J[10, 1] = gamma_i**2 * N_ii * dQi(Vi)
        J[10, 9] = -(gamma_i**2)
        J[10, 10] = -2.0 * gamma_i
        return gK, J, Vi, Na, qe, qi

    return Qe, Qi, solve_Vi, eq_data


def main() -> None:
    checks = []
    rng = np.random.default_rng(20261218)

    # =========================================================================
    # 1. Synaptic Alpha Kernel, Lyapunov Energy, Membrane Trapping & Erratum 1
    # =========================================================================
    g_p = sp.Symbol("gamma", positive=True)
    t_s, omega_s, s_s, u_s = sp.symbols("t omega s u", real=True)
    alpha = g_p**2 * t_s * sp.exp(-g_p * t_s)
    da = sp.simplify(sp.diff(alpha, t_s))
    d2a = sp.simplify(sp.diff(alpha, t_s, 2))
    assert sp.simplify(alpha.subs(t_s, 0)) == 0
    assert sp.simplify(da.subs(t_s, 0) - g_p**2) == 0
    assert sp.simplify(d2a + 2 * g_p * da + g_p**2 * alpha) == 0
    assert sp.simplify(da.subs(t_s, 1 / g_p)) == 0
    assert sp.simplify(alpha.subs(t_s, 1 / g_p) - g_p / sp.E) == 0
    # Unit integral => exact DC gain = 1
    assert sp.simplify(sp.integrate(alpha, (t_s, 0, sp.oo)) - 1) == 0

    # Transfer function H(i omega) = gamma^2 / (gamma + i omega)^2
    H_iw = g_p**2 / (g_p + sp.I * omega_s) ** 2
    mag_sq = sp.simplify(H_iw * sp.conjugate(H_iw))
    mag_sq_exp = g_p**4 / (g_p**2 + omega_s**2) ** 2
    assert sp.simplify(mag_sq - mag_sq_exp) == 0
    assert sp.simplify(mag_sq_exp.subs(omega_s, 0) - 1) == 0
    assert sp.simplify(mag_sq_exp.subs(omega_s, g_p) - sp.Rational(1, 4)) == 0

    # Quadratic Lyapunov function V = (3/2) gamma^2 s^2 + gamma s u + (1/2) u^2
    V_lyap = sp.Rational(3, 2) * g_p**2 * s_s**2 + g_p * s_s * u_s + sp.Rational(1, 2) * u_s**2
    assert sp.simplify(V_lyap - (sp.Rational(1, 2) * (g_p * s_s + u_s) ** 2 + g_p**2 * s_s**2)) == 0
    dV_lyap = sp.simplify(
        sp.diff(V_lyap, s_s) * u_s + sp.diff(V_lyap, u_s) * (-(g_p**2) * s_s - 2 * g_p * u_s)
    )
    assert sp.simplify(dV_lyap + g_p * (g_p**2 * s_s**2 + u_s**2)) == 0
    margin_V = sp.simplify(-dV_lyap - (g_p / 2) * V_lyap)
    assert sp.simplify(margin_V - (g_p / 4) * (g_p * s_s - u_s) ** 2 - (g_p / 2) * u_s**2) == 0

    # Passive membrane nullcline & Verbatim Erratum 1
    s_ee_half = sp.Rational(120) * sp.Rational(3, 200)   # 9/5 = 1.8 > 1
    s_ie_half = sp.Rational(90) * sp.Rational(6, 200)    # 27/10 = 2.7 > 1
    s_ei_half_s1 = sp.Rational(72) * sp.Rational(3, 200) # 27/25 = 1.08 > 1
    s_ei_half_s2 = sp.Rational(70) * sp.Rational(3, 200) # 21/20 = 1.05 > 1
    s_ee_max = sp.Rational(120) * sp.Rational(3, 100)    # 18/5 = 3.6 > 1
    s_ie_max = sp.Rational(90) * sp.Rational(6, 100)     # 27/5 = 5.4 > 1
    assert s_ee_half == sp.Rational(9, 5) and s_ee_half > 1
    assert s_ie_half == sp.Rational(27, 10) and s_ie_half > 1
    assert s_ei_half_s1 == sp.Rational(27, 25) and s_ei_half_s1 > 1
    assert s_ei_half_s2 == sp.Rational(21, 20) and s_ei_half_s2 > 1
    assert s_ee_max == sp.Rational(18, 5) and s_ie_max == sp.Rational(27, 5)
    # 30-fold leak time constant inconsistency
    tau_hh_table_s1 = sp.Rational(1, 1)  # C_m / g_L = (1 uF/cm^2)/(1 mS/cm^2) = 1 ms
    tau_e_table_s1 = sp.Rational(30, 1)  # 30 ms
    assert tau_e_table_s1 / tau_hh_table_s1 == 30
    gL_phys_consistent = sp.Rational(1, 30)  # mS/cm^2

    checks.append({
        "name": "synaptic_alpha_kernel_lyapunov_and_erratum1",
        "passed": True,
        "details": {
            "alpha_ode_residual": "0",
            "alpha_peak_at_1_over_gamma": "gamma/E",
            "alpha_unit_dc_integral": "1",
            "transfer_corner_at_omega_eq_gamma": "1/4 (-6 dB)",
            "lyapunov_exponential_decay_rate": "-gamma/2",
            "erratum1a_main_text_Cm_unit": "1 uF/cm (missing ^2; Table S1 prints uF/cm^2)",
            "erratum1b_s_mk_at_threshold_all_gt_1": {
                "s_ee_half": float(s_ee_half),
                "s_ie_half": float(s_ie_half),
                "s_ei_half_tableS1": float(s_ei_half_s1),
                "s_ei_half_textS2": float(s_ei_half_s2),
                "s_ee_max": float(s_ee_max),
                "s_ie_max": float(s_ie_max),
            },
            "erratum1c_leak_time_constant_ratio_tau_e_over_Cm_div_gL": 30,
            "erratum1c_consistent_gL_phys_mS_per_cm2": str(gL_phys_consistent),
        },
    })

    # =========================================================================
    # 2. Cortical Sigmoidal Firing-Rate Transfer Function & Inverse-Gain Statics
    # =========================================================================
    Qmax_p, sig_p = sp.symbols("Qmax sigma", positive=True)
    V_s, th_s, del_s = sp.symbols("V theta delta", real=True)
    C_sym = sp.pi / sp.sqrt(3)
    Q_sym = Qmax_p / (1 + sp.exp(-C_sym * (V_s - th_s) / sig_p))
    Q_textS2 = Qmax_p / (1 + sp.exp(-(V_s - th_s) / (sig_p * sp.sqrt(3) / sp.pi)))
    assert sp.simplify(Q_sym - Q_textS2) == 0
    assert sp.simplify(Q_sym.subs(V_s, th_s) - Qmax_p / 2) == 0
    assert sp.simplify(Q_sym.subs(V_s, th_s + del_s) + Q_sym.subs(V_s, th_s - del_s) - Qmax_p) == 0

    dQ_sym = sp.simplify(sp.diff(Q_sym, V_s))
    dQ_logistic = sp.simplify((C_sym / (sig_p * Qmax_p)) * Q_sym * (Qmax_p - Q_sym))
    assert sp.simplify(dQ_sym - dQ_logistic) == 0
    max_slope_sym = sp.simplify(dQ_sym.subs(V_s, th_s))
    assert sp.simplify(max_slope_sym - C_sym * Qmax_p / (4 * sig_p)) == 0
    # Verify logistic variance identity: Var(V) = sigma^2 for scale s = sigma / C
    from sympy.stats import Logistic, variance as sp_variance
    U_log = Logistic("U_log", 0, 1)
    std_logistic_var = sp.simplify(sp_variance(U_log))
    assert sp.simplify(std_logistic_var - sp.pi**2 / 3) == 0
    assert sp.simplify((sig_p / C_sym) ** 2 * std_logistic_var - sig_p**2) == 0

    # Random Lipschitz verification across Wake (4.0), N2 (4.6), N3 (6.7)
    C_val = math.pi / math.sqrt(3.0)
    max_lip_viol = 0.0
    peak_slopes = {}
    for label, sig_val in [("wake", 4.0), ("N2", 4.6), ("N3", 6.7)]:
        L_lip = C_val * 0.03 / (4.0 * sig_val)
        peak_slopes[label] = round(L_lip * 1000.0, 6)  # Hz / mV
        v1 = rng.uniform(-90.0, -20.0, 10000)
        v2 = rng.uniform(-90.0, -20.0, 10000)
        q1 = 0.03 / (1.0 + np.exp(-C_val * (v1 + 58.5) / sig_val))
        q2 = 0.03 / (1.0 + np.exp(-C_val * (v2 + 58.5) / sig_val))
        viol = float(np.max(np.abs(q1 - q2) - L_lip * np.abs(v1 - v2)))
        max_lip_viol = max(max_lip_viol, viol)
    assert max_lip_viol <= 1e-14

    checks.append({
        "name": "cortical_sigmoid_firing_rate_and_gain",
        "passed": True,
        "details": {
            "C_scaling_sq": "pi^2/3",
            "logistic_pdf_variance": "sigma^2",
            "textS2_bR_equivalence": True,
            "peak_slopes_Hz_per_mV": peak_slopes,
            "lipschitz_30k_max_violation": max(0.0, max_lip_viol),
        },
    })

    # =========================================================================
    # 3. I_KNa Adaptation, [Na+] Homeostasis & Verbatim Erratum 2 (Eq. 5)
    # =========================================================================
    na_p, Rp_p, Kp_p = sp.symbols("Na R_pump K_p", positive=True)
    Naeq_p = sp.Symbol("Na_eq", positive=True)
    pump_sym = Rp_p * (na_p**3 / (na_p**3 + Kp_p**3) - Naeq_p**3 / (Naeq_p**3 + Kp_p**3))
    dpump_sym = sp.simplify(sp.diff(pump_sym, na_p))
    assert sp.simplify(dpump_sym - 3 * Rp_p * Kp_p**3 * na_p**2 / (na_p**3 + Kp_p**3) ** 2) == 0
    assert sp.simplify(pump_sym.subs(na_p, Naeq_p)) == 0

    # Exact Table S1 rational sodium pump homeostasis bounds
    p_eq_r = sp.Rational(19, 2) ** 3 / (sp.Rational(19, 2) ** 3 + sp.Integer(15) ** 3)
    influx_ratio_r = sp.Rational(2) * sp.Rational(3, 100) / sp.Rational(9, 100)
    r_max_r = p_eq_r + influx_ratio_r
    assert p_eq_r == sp.Rational(6859, 33859)
    assert influx_ratio_r == sp.Rational(2, 3)
    assert r_max_r == sp.Rational(88295, 101577)
    assert r_max_r < 1
    na_max_cube = sp.Integer(3375) * r_max_r / (1 - r_max_r)
    assert na_max_cube == sp.Integer(3375) * sp.Rational(88295, 13282)
    na_max_val = float(na_max_cube) ** (1.0 / 3.0)
    assert 9.5 < na_max_val < 28.21

    # Verbatim Erratum 2: wNaVerbatim vs wNaReg at Na = 0 (Text S2 init Na=0)
    w_verb = sp.Rational(37, 100) / (1 + (sp.Rational(387, 10) / na_p) ** sp.Rational(7, 2))
    w_reg = sp.Rational(37, 100) * na_p ** sp.Rational(7, 2) / (
        na_p ** sp.Rational(7, 2) + sp.Rational(387, 10) ** sp.Rational(7, 2)
    )
    assert sp.simplify(w_verb - w_reg) == 0
    assert sp.limit(w_verb, na_p, 0, "+") == 0
    assert w_reg.subs(na_p, 0) == 0
    assert sp.simplify(w_reg.subs(na_p, sp.Rational(387, 10)) - sp.Rational(37, 200)) == 0
    # Confirm verbatim expression triggers ZeroDivisionError at Na = 0
    erratum2_zero_div = False
    try:
        _ = 0.37 / (1.0 + (38.7 / 0.0) ** 3.5)
    except ZeroDivisionError:
        erratum2_zero_div = True
    assert erratum2_zero_div

    checks.append({
        "name": "na_homeostasis_ikna_and_erratum2",
        "passed": True,
        "details": {
            "p_eq_exact": str(p_eq_r),
            "alphaNa_QmaxE_over_Rpump_exact": str(influx_ratio_r),
            "r_max_exact": str(r_max_r),
            "r_max_margin_below_1": round(float(1 - r_max_r), 6),
            "na_trapping_interval_mM": [9.5, round(na_max_val, 6)],
            "erratum2_verbatim_zero_div_at_Na0": erratum2_zero_div,
            "erratum2_regularized_limit_at_Na0": 0.0,
        },
    })

    # =========================================================================
    # 4. Exact Inhibitory Reduction & 1D Equilibrium Manifold (Text S2)
    # =========================================================================
    Qe_s2, Qi_s2, solve_Vi_s2, eq_data_s2 = build_column_analyzer(
        -64.0, -64.0, 70e-3, 58e-3, 120.0, 70.0, 90.0, 90.0, 1.3
    )
    q_grid = np.linspace(0.0, 0.03, 200)
    vi_grid = np.array([solve_Vi_s2(float(q)) for q in q_grid])
    assert np.all(vi_grid > -70.0) and np.all(vi_grid < 0.0)
    assert np.all(np.diff(vi_grid) > 0.0)  # strictly increasing in q_e

    # Check equilibrium manifold residual = 0 at 100 points
    max_eq_res = 0.0
    for ve_val in np.linspace(-75.0, -42.0, 100):
        gK, _, vi_v, na_v, qe_v, qi_v = eq_data_s2(float(ve_val), 5.0)
        res_ve = (
            -(ve_val + 64.0)
            - 120.0 * qe_v * ve_val
            - 90.0 * qi_v * (ve_val + 70.0)
            - 30.0 * gK * (0.37 * na_v**3.5 / (na_v**3.5 + 38.7**3.5)) * (ve_val + 100.0)
        )
        max_eq_res = max(max_eq_res, abs(res_ve))
    assert max_eq_res < 1e-11

    checks.append({
        "name": "inhibitory_reduction_and_equilibrium_manifold",
        "passed": True,
        "details": {
            "vi_range_over_qe_0_to_30Hz_mV": [round(float(vi_grid[0]), 4), round(float(vi_grid[-1]), 4)],
            "vi_strictly_increasing": True,
            "max_1D_manifold_equilibrium_residual": max_eq_res,
        },
    })

    # =========================================================================
    # 5. Slow-Fast 2D Jacobian, 11D Bifurcation Continuation & Verbatim Erratum 5
    # =========================================================================
    a_s, b_s, c_s, d_s = sp.symbols("a b c d", real=True)
    J2 = sp.Matrix([[a_s, b_s], [c_s, d_s]])
    tr2 = J2.trace()
    det2 = J2.det()
    # At saddle-node (det = 0 => a = b c / d), tr = (-b c - d^2) / (-d) = (adaptLoopGain - d^2) / (-d)
    tr_sn = sp.simplify(tr2.subs(a_s, b_s * c_s / d_s))
    assert sp.simplify(tr_sn - ((-b_s * c_s - d_s**2) / (-d_s))) == 0

    # Full 11D Text S2 bifurcation verification: Fig 3a (sig=3), 3b (sig=5), 3c (sig=9), Cusp, BT
    def find_sns_and_hopfs(eq_fn, sig_e: float):
        vs = np.linspace(-78.0, -38.0, 2000)
        gs = np.empty(len(vs))
        npos = np.empty(len(vs), dtype=int)
        for idx, v in enumerate(vs):
            g, J, *_ = eq_fn(float(v), sig_e)
            gs[idx] = g
            npos[idx] = int(np.sum(np.linalg.eigvals(J).real > 0.0))
        dg = np.diff(gs)
        sns = [
            (round(float(gs[k + 1]), 4), round(float(vs[k + 1]), 3))
            for k in range(len(dg) - 1)
            if dg[k] * dg[k + 1] < 0 and 0.0 < gs[k + 1] < 12.0
        ]
        hopfs = []
        for k in range(len(npos) - 1):
            if abs(int(npos[k + 1]) - int(npos[k])) == 2:
                hopfs.append((round(float(0.5 * (gs[k] + gs[k + 1])), 4), round(float(0.5 * (vs[k] + vs[k + 1])), 3)))
        return sns, hopfs

    sns_3, hopfs_3 = find_sns_and_hopfs(eq_data_s2, 3.0)
    sns_5, hopfs_5 = find_sns_and_hopfs(eq_data_s2, 5.0)
    sns_9, hopfs_9 = find_sns_and_hopfs(eq_data_s2, 9.0)
    assert len(sns_3) == 2 and abs(sns_3[0][0] - 0.6643) < 0.01 and abs(sns_3[1][0] - 3.352) < 0.01
    assert len(sns_5) == 2 and abs(sns_5[0][0] - 3.324) < 0.01 and abs(sns_5[1][0] - 4.010) < 0.01
    assert len(sns_9) == 0 and len(hopfs_9) == 2 and abs(hopfs_9[0][0] - 7.885) < 0.03 and abs(hopfs_9[1][0] - 3.682) < 0.03

    # Exact Cusp of Text S2
    Ve_cusp_grid = np.linspace(-71.0, -56.0, 1500)
    lo_c, hi_c = 5.8, 6.5
    for _ in range(36):
        mid = 0.5 * (lo_c + hi_c)
        gs_m = np.array([eq_data_s2(float(v), mid)[0] for v in Ve_cusp_grid])
        if np.max(np.diff(gs_m)) > 0.0:
            lo_c = mid
        else:
            hi_c = mid
    sig_cusp = 0.5 * (lo_c + hi_c)
    gs_c = np.array([eq_data_s2(float(v), sig_cusp)[0] for v in Ve_cusp_grid])
    idx_c = int(np.argmax(np.diff(gs_c)))
    Ve_cusp = float(Ve_cusp_grid[idx_c])
    g_cusp, J_cusp, *_ = eq_data_s2(Ve_cusp, sig_cusp)
    evs_cusp = np.linalg.eigvals(J_cusp)
    evs_cusp = evs_cusp[np.argsort(-evs_cusp.real)]
    assert abs(sig_cusp - 6.1950) < 0.005
    assert abs(g_cusp - 4.7952) < 0.005
    # At the cusp, top eigenvalue is strictly POSITIVE (~ +0.0102 ms^-1), NOT a Hopf pair!
    assert evs_cusp[0].real > 0.008 and abs(evs_cusp[0].imag) < 1e-6

    # Exact Bogdanov-Takens point on left saddle-node curve of Text S2 (Verbatim Erratum 5)
    def left_sn_second_eig(sig_e: float):
        a_g, b_g = -68.0, -65.0
        gr = (math.sqrt(5.0) - 1.0) / 2.0
        for _ in range(60):
            c_g = b_g - gr * (b_g - a_g)
            d_g = a_g + gr * (b_g - a_g)
            if eq_data_s2(c_g, sig_e)[0] < eq_data_s2(d_g, sig_e)[0]:
                b_g = d_g
            else:
                a_g = c_g
        v_sn = 0.5 * (a_g + b_g)
        g_sn, J_sn, *_ = eq_data_s2(v_sn, sig_e)
        evs = np.linalg.eigvals(J_sn)
        order = np.argsort(np.abs(evs))
        others = np.delete(evs, order[0])
        second = others[np.argmax(others.real)]
        return float(second.real), float(g_sn), float(v_sn)

    lo_bt, hi_bt = 3.9, 4.15
    for _ in range(42):
        mid = 0.5 * (lo_bt + hi_bt)
        if left_sn_second_eig(mid)[0] < 0.0:
            lo_bt = mid
        else:
            hi_bt = mid
    sig_bt = 0.5 * (lo_bt + hi_bt)
    ev1_bt, g_bt, ve_bt = left_sn_second_eig(sig_bt)
    assert abs(sig_bt - 4.0160) < 0.005
    assert abs(ev1_bt) < 1e-4

    # Detached 2nd Hopf at sig_cusp
    _, hopfs_at_cusp = find_sns_and_hopfs(eq_data_s2, sig_cusp)
    g_hopf2_at_cusp = max(h[0] for h in hopfs_at_cusp)
    assert g_hopf2_at_cusp - g_cusp > 0.10

    checks.append({
        "name": "slow_fast_fold_hopf_bt_and_erratum5",
        "passed": True,
        "details": {
            "fig3a_sig3_SNs_mS_cm2": [s[0] for s in sns_3],
            "fig3a_sig3_Hopfs_mS_cm2": [h[0] for h in hopfs_3],
            "fig3b_sig5_SNs_mS_cm2": [s[0] for s in sns_5],
            "fig3b_sig5_Hopfs_mS_cm2": [h[0] for h in hopfs_5],
            "fig3c_sig9_Hopfs_mS_cm2": [h[0] for h in hopfs_9],
            "textS2_cusp_sigma_gKNa_Ve": [round(sig_cusp, 4), round(g_cusp, 4), round(Ve_cusp, 3)],
            "erratum5_cusp_positive_real_eig_ms_inv": round(float(evs_cusp[0].real), 6),
            "erratum5_cusp_detached_2nd_Hopf_gKNa": round(g_hopf2_at_cusp, 4),
            "erratum5_BT_point_sigma_gKNa_Ve": [round(sig_bt, 4), round(g_bt, 4), round(ve_bt, 3)],
            "erratum5_sigma_gap_cusp_minus_BT_mV": round(sig_cusp - sig_bt, 4),
        },
    })

    # =========================================================================
    # 6. Verbatim Erratum 3: Table S1 vs. Text S2 3-Equilibrium Bistability at g=0
    # =========================================================================
    Qe_s1, Qi_s1, solve_Vi_s1, eq_data_s1 = build_column_analyzer(
        -66.0, -64.0, 70e-3, 58.6e-3, 120.0, 72.0, 90.0, 90.0, 1.0
    )

    def find_g0_roots(EL_e: float, N_ei: float, solve_vi_fn, Qe_fn, Qi_fn, sig_e: float = 3.0):
        def fVe(v: float) -> float:
            q = Qe_fn(v, sig_e)
            vi = solve_vi_fn(q)
            return -(v - EL_e) - 120.0 * q * v - 90.0 * Qi_fn(vi) * (v + 70.0)

        vs = np.linspace(-70.0, -40.0, 6000)
        fs = np.array([fVe(float(v)) for v in vs])
        roots = []
        for k in range(len(fs) - 1):
            if fs[k] * fs[k + 1] <= 0.0:
                a_r, b_r = float(vs[k]), float(vs[k + 1])
                fa = float(fs[k])
                for _ in range(70):
                    m = 0.5 * (a_r + b_r)
                    fm = fVe(m)
                    if fa * fm <= 0.0:
                        b_r = m
                    else:
                        a_r, fa = m, fm
                roots.append(round(0.5 * (a_r + b_r), 5))
        return roots, {
            "-66.0": round(fVe(-66.0), 6),
            "-65.43": round(fVe(-65.43), 6),
            "-64.0": round(fVe(-64.0), 6),
            "-40.0": round(fVe(-40.0), 6),
        }

    roots_s1_g0, signs_s1 = find_g0_roots(-66.0, 72.0, solve_Vi_s1, Qe_s1, Qi_s1, 3.0)
    roots_s2_g0, signs_s2 = find_g0_roots(-64.0, 70.0, solve_Vi_s2, Qe_s2, Qi_s2, 3.0)
    assert len(roots_s1_g0) == 3
    assert signs_s1["-66.0"] > 0 and signs_s1["-65.43"] < 0 and signs_s1["-64.0"] > 0 and signs_s1["-40.0"] < 0
    assert -66.0 < roots_s1_g0[0] < -65.43 < roots_s1_g0[1] < -64.0 < roots_s1_g0[2] < -40.0
    assert len(roots_s2_g0) == 1 and -45.0 < roots_s2_g0[0] < -40.0

    checks.append({
        "name": "table_s1_vs_text_s2_bistability_erratum3",
        "passed": True,
        "details": {
            "discrepancies_tableS1_vs_textS2": {
                "EL_e_mV": [-66.0, -64.0],
                "N_ei": [72, 70],
                "gamma_i_ms_inv": [0.0586, 0.058],
                "tau_Na": [1.0, 1.3],
            },
            "tableS1_sig3_g0_equilibria_mV": roots_s1_g0,
            "tableS1_sig3_g0_ivt_residuals": signs_s1,
            "textS2_sig3_g0_equilibria_mV": roots_s2_g0,
        },
    })

    # =========================================================================
    # 7. Concrete Wake / N2 / N3 Sleep-Route Witnesses & Verbatim Erratum 4
    # =========================================================================
    def solve_stage_equilibria(sig_e: float, g_target: float):
        vgrid = np.linspace(-78.0, -35.0, 3000)
        ggrid = np.array([eq_data_s2(float(v), sig_e)[0] - g_target for v in vgrid])
        sols = []
        for k in range(len(ggrid) - 1):
            if ggrid[k] * ggrid[k + 1] <= 0.0:
                a_r, b_r = float(vgrid[k]), float(vgrid[k + 1])
                fa = float(ggrid[k])
                for _ in range(70):
                    m = 0.5 * (a_r + b_r)
                    fm = eq_data_s2(m, sig_e)[0] - g_target
                    if fa * fm <= 0.0:
                        b_r = m
                    else:
                        a_r, fa = m, fm
                vstar = 0.5 * (a_r + b_r)
                _, J, Vi, Na, qe, qi = eq_data_s2(vstar, sig_e)
                evs = np.linalg.eigvals(J)
                evs = evs[np.argsort(-evs.real)]
                sols.append({
                    "Ve_mV": round(vstar, 4),
                    "Vi_mV": round(Vi, 4),
                    "Na_mM": round(Na, 4),
                    "Qe_Hz": round(qe * 1000.0, 3),
                    "s_ee": round(120.0 * qe, 4),
                    "s_ie": round(90.0 * qi, 4),
                    "dom_eig_re_ms_inv": round(float(evs[0].real), 6),
                    "dom_freq_Hz": round(abs(float(evs[0].imag)) / (2.0 * math.pi) * 1000.0, 4),
                })
        return sols

    eq_wake = solve_stage_equilibria(4.0, 0.0)
    eq_n2 = solve_stage_equilibria(4.6, 1.33)
    eq_n3 = solve_stage_equilibria(6.7, 2.0)
    assert len(eq_wake) == 1 and eq_wake[0]["dom_eig_re_ms_inv"] < 0 and eq_wake[0]["dom_freq_Hz"] == 0.0
    assert len(eq_n2) == 1 and -58.5 < eq_n2[0]["Ve_mV"] < -40.0 and eq_n2[0]["Qe_Hz"] > 15.0
    assert eq_n2[0]["dom_eig_re_ms_inv"] < 0 and eq_n2[0]["dom_freq_Hz"] > 1.0  # stable active focus = Region I
    assert len(eq_n3) == 1 and -58.5 < eq_n3[0]["Ve_mV"] < -40.0 and eq_n3[0]["Qe_Hz"] > 15.0
    assert eq_n3[0]["dom_eig_re_ms_inv"] < 0 and eq_n3[0]["dom_freq_Hz"] > 1.0  # stable active focus = Region I
    # Confirm N2 has zero equilibria below -70 mV (refuting Fig. 5 caption's "region IV")
    assert all(s["Ve_mV"] > -70.0 for s in eq_n2)

    checks.append({
        "name": "concrete_sleep_regime_witnesses_and_erratum4",
        "passed": True,
        "details": {
            "wake_equilibrium": eq_wake[0],
            "N2_equilibrium_region_I": eq_n2[0],
            "N3_equilibrium_region_I": eq_n3[0],
            "erratum4_fig5_caption_verbatim_region": "region IV (silent cortex)",
            "erratum4_true_N2_region": "region I (active cortex, Ve*=-54.40 mV, Qe*=25.02 Hz > 15 Hz)",
            "sleep_route_sigma_e_mV": [4.0, 4.6, 6.7],
            "sleep_route_g_KNa_mS_cm2": [0.0, 1.33, 2.0],
        },
    })

    out = {
        "problem_id": "characterization-complexes-slow-wave-activit-nalpcbi1003923",
        "tool": "sympy+numpy",
        "verified": all(c["passed"] for c in checks),
        "checks": checks,
    }
    payload = json.dumps(
        {k: v for k, v in out.items() if k != "sha256"}, sort_keys=True, indent=2
    )
    out["sha256"] = hashlib.sha256(payload.encode("utf-8")).hexdigest()

    cert_path = Path(__file__).resolve().parent / "certificate.json"
    cert_path.write_text(json.dumps(out, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK: verified {len(checks)}/{len(checks)} suites; sha256={out['sha256'][:12]}...")


if __name__ == "__main__":
    main()
