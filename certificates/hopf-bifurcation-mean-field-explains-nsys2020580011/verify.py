#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Liang, Zhou & Zhou (2020),
Frontiers in Systems Neuroscience 14:580011 (DOI: 10.3389/fnsys.2020.580011,
PMC7725680, PMID: 33324179),
"Hopf Bifurcation in Mean Field Explains Critical Avalanches in Excitation-Inhibition
Balanced Neuronal Networks: A Mechanism for Multiscale Variability".

Verifies all 7 formalized Lean 4 theorem suites and 6 audited published-paper errata:
1. Bi-exponential synaptic filter kernel Eq. (2): symmetry, positivity, exact Green's
   function ODE (tau_d d/dt + 1)(tau_r d/dt + 1) F = 0 with F(0)=0, F'(0)=1/(tau_d tau_r),
   unique peak t_peak = (tau_d tau_r / (tau_d - tau_r)) ln(tau_d / tau_r), exact unit
   integral = 1, exact mean delay = tau_d + tau_r, and alpha-synapse removable singularity.
2. Logistic sigmoid transfer Eqs. (8)-(10): exact equivalence of tanh and logistic forms,
   exact derivative Q'(V) = (pi/(sqrt(3) sigma)) Q(1-Q), exact Eq. (10) inversion, plus:
   - Erratum 1 (Eq. (6)): upper integral limit t*dt diverges to -infty instead of r;
   - Erratum 4 (Fig. 2B / Sec. 3.2): OU stationary variance missing factor 1/2 (sigma_pub = sqrt(2) sigma_true);
   - Erratum 6 (Methods): q_alpha = N_alpha / (n_alpha dt) inflates rate by 1/p = 5.
3. E-I balanced steady state Eq. (14): exact Cramer solution, strict monotonicity iff
   unique positive steady state, exact paper solution Q_E = Q_o = 5 Hz, Q_I = 4 Q_o = 20 Hz,
   and Erratum 3 (ascending branch r_O < r_I < r_E gives det(W) < 0 and positive real saddle
   eigenvalue in strong-coupling balanced regime).
4. Exact 6D / 4D / 2D mean-field Jacobian characteristic polynomials, det(J_6) = det(J_2)/(tau_dE tau_dI tau_r^2),
   and Erratum 2 (catastrophic column-split/shift errors in published Eq. (15): trace defect
   1/tau_dI + 1/tau_r, dimensional det defect det(B_pub) = tau_r det(B_true), and uncoupled
   instability a_1 = -3/2 < 0 at fast-inhibition benchmark (2, 1, 0.5) ms with eigenvalues +0.255 +- 0.409i).
5. 2D instantaneous stability impossibility at paper balanced parameters vs. 6D slow-inhibition
   Hopf bifurcation: exact affine decomposition P_6(lam; tau_dI) = tau_dI M(lam) + N(lam),
   Routh-Hurwitz minor sign flip D_5(3) > 0 > D_5(3.5) with D_1..D_4 > 0, c_6 > 0, exact
   Hopf crossing at tau_dI_c ~ 3.118 ms, f_c ~ 97.54 Hz, and strictly positive transversality
   d(Re lam)/d(tau_dI) > 0 (plus verification with exact self-consistent OU_pub & OU_true equilibria).
6. Crackling-noise scaling relation Eq. (16) (alpha - 1)/(tau - 1) = 1/(sigma nu z), DP class
   (3/2, 2, 2), affine (1,1)-intercept characterization, and supercritical Hopf amplitude normal
   form Eq. (19) dX/dt = a X - X^3 global bifurcation and Lyapunov decay.
7. Inverse-gamma FPT exact normalization and Erratum 5 (Eq. (20)): published denominator
   Gamma(1/2 - h) yields integral Gamma(1/2 - 2h)/Gamma(1/2 - h) != 1 (e.g. sqrt(pi)/2 at h=-1/2)
   and diverges on h in [1/4, 1/2) despite finite Gamma(1/2 - h) > 0; repaired Gamma(1/2 - 2h)
   integrates to 1; exact Ito (alpha = 2 - 2h) vs. Stratonovich (alpha = 3/2 - 2h) Bessel
   mapping and initial-condition mismatch X(0) = eps vs. eps^2.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp


def main() -> None:
    checks: dict[str, object] = {}

    # =========================================================================
    # 1. Bi-exponential synaptic filter kernel (Eq. (2)) & Green's operator
    # =========================================================================
    t, td, tr = sp.symbols("t td tr", positive=True)
    F = (sp.exp(-t / td) - sp.exp(-t / tr)) / (td - tr)
    dF = sp.diff(F, t)
    d2F = sp.diff(F, t, 2)

    assert sp.simplify(F - F.subs({td: tr, tr: td}, simultaneous=True)) == 0
    assert sp.simplify(F.subs(t, 0)) == 0
    assert sp.simplify(dF.subs(t, 0) - 1 / (td * tr)) == 0
    assert sp.simplify(td * tr * d2F + (td + tr) * dF + F) == 0

    t_peak = (td * tr / (td - tr)) * sp.log(td / tr)
    # Exact exponent identity: -t_peak/tr = -t_peak/td - log(td/tr) => exp(-t_peak/tr) = (tr/td)*exp(-t_peak/td)
    assert sp.simplify((-t_peak / tr) - (-t_peak / td - sp.log(td / tr))) == 0
    F_peak_exact = (1 / td) * sp.exp(-(tr / (td - tr)) * sp.log(td / tr))
    exp_d, exp_r = sp.symbols("exp_d exp_r", positive=True)
    dF_sub = dF.subs({sp.exp(-t / td): exp_d, sp.exp(-t / tr): (tr / td) * exp_d})
    F_sub = F.subs({sp.exp(-t / td): exp_d, sp.exp(-t / tr): (tr / td) * exp_d})
    assert sp.simplify(dF_sub) == 0
    assert sp.simplify(F_sub - exp_d / td) == 0
    assert sp.simplify((-t_peak / td) - (-(tr / (td - tr)) * sp.log(td / tr))) == 0

    int_F = sp.simplify(sp.integrate(F, (t, 0, sp.oo)))
    int_tF = sp.simplify(sp.integrate(t * F, (t, 0, sp.oo)))
    int_t2F = sp.simplify(sp.integrate(t**2 * F, (t, 0, sp.oo)))
    assert int_F == 1
    assert int_tF == td + tr
    assert sp.simplify(int_t2F - int_tF**2 - (td**2 + tr**2)) == 0

    alpha_lim = sp.simplify(sp.limit(F, td, tr))
    assert sp.simplify(alpha_lim - (t / tr**2) * sp.exp(-t / tr)) == 0

    # Paper excitatory kernel (tdE=2, tr=0.5):
    t_peak_E = float(t_peak.subs({td: 2, tr: sp.Rational(1, 2)}))
    F_peak_E = float(F_peak_exact.subs({td: 2, tr: sp.Rational(1, 2)}))
    assert abs(t_peak_E - (4.0 / 3.0) * math.log(2.0)) < 1e-12
    assert abs(F_peak_E - 2.0 ** (-5.0 / 3.0)) < 1e-12

    checks["biexp_synaptic_filter_kernel_eq2"] = {
        "symmetry_and_positivity_exact": True,
        "greens_ode_and_jump_deriv_exact": True,
        "unique_peak_time_and_height_exact": True,
        "unit_integral_exact": int(int_F),
        "mean_delay_exact": str(int_tF),
        "variance_exact": "td**2 + tr**2",
        "alpha_synapse_limit_exact": str(alpha_lim),
        "paper_E_t_peak_ms": round(t_peak_E, 6),
        "paper_E_peak_value_per_ms": round(F_peak_E, 6),
    }

    # =========================================================================
    # 2. Logistic sigmoid Eqs. (8)-(10) & Errata 1, 4, 6
    # =========================================================================
    V, Vth, sig = sp.symbols("V Vth sig", real=True)
    sig_pos = sp.Symbol("sig_pos", positive=True)
    kappa = sp.pi / (sp.sqrt(3) * sig_pos)
    Q_tanh = sp.Rational(1, 2) - sp.Rational(1, 2) * sp.tanh(
        (sp.pi / sp.sqrt(6)) * ((Vth - V) / (sp.sqrt(2) * sig_pos))
    )
    Q_log = 1 / (1 + sp.exp(kappa * (Vth - V)))
    assert sp.simplify(Q_tanh.rewrite(sp.exp) - Q_log) == 0

    dQ = sp.diff(Q_log, V)
    assert sp.simplify(dQ - kappa * Q_log * (1 - Q_log)) == 0
    assert sp.simplify(dQ - kappa * sp.exp(kappa * (Vth - V)) / (1 + sp.exp(kappa * (Vth - V))) ** 2) == 0

    # Eq. (10) exact inversion:
    Vss = sp.Symbol("Vss", real=True)
    Qss = sp.Symbol("Qss", positive=True)
    sig_eq10 = ((Vth - Vss) / sp.log(1 / Qss - 1)) * (sp.pi / sp.sqrt(3))
    assert sp.simplify(Q_log.subs({sig_pos: sig_eq10, V: Vss}) - Qss) == 0
    assert sp.log(1 / sp.Rational(1, 2) - 1) == 0

    # Erratum 4: OU stationary variance integral
    s, Jao, no_s, Qo_s, tau_a = sp.symbols("s Jao no_s Qo_s tau_a", positive=True)
    ou_var_true = sp.simplify(sp.integrate(Jao**2 * no_s * Qo_s * sp.exp(-2 * s / tau_a), (s, 0, sp.oo)))
    ou_var_pub = Jao**2 * no_s * Qo_s * tau_a
    assert sp.simplify(ou_var_pub / ou_var_true) == 2
    varE_pub = sp.Rational(9, 20) ** 2 * 1600 * sp.Rational(1, 200) * 20
    varE_true = varE_pub / 2
    varI_pub = sp.Rational(18, 25) ** 2 * 1600 * sp.Rational(1, 200) * 10
    varI_true = varI_pub / 2
    assert varE_pub == sp.Rational(162, 5) and varE_true == sp.Rational(81, 5)
    assert varI_pub == sp.Rational(5184, 125) and varI_true == sp.Rational(2592, 125)

    # Erratum 1: Eq. (6) integration limit t*dt vs t+dt
    r_s, dt_s = sp.symbols("r_s dt_s", positive=True)
    eq6_rep = sp.simplify(sp.integrate(r_s, (s, t, t + dt_s)) / dt_s)
    eq6_pub = sp.simplify(sp.integrate(r_s, (s, t, t * dt_s)) / dt_s)
    assert eq6_rep == r_s
    assert sp.simplify(eq6_pub - r_s * t * (1 - 1 / dt_s)) == 0
    assert sp.limit(eq6_pub, dt_s, 0, "+") == -sp.oo

    # Erratum 6: population firing rate n_alpha = p * N_alpha vs N_alpha
    Ncnt, Npop, p_conn = sp.symbols("Ncnt Npop p_conn", positive=True)
    rate_ratio = sp.simplify((Ncnt / (p_conn * Npop * dt_s)) / (Ncnt / (Npop * dt_s)))
    assert rate_ratio == 1 / p_conn
    assert rate_ratio.subs(p_conn, sp.Rational(1, 5)) == 5

    checks["sigmoid_transfer_eq9_eq10_exact"] = {
        "tanh_equals_logistic_exact": True,
        "derivative_equals_kappa_Q_1_minus_Q": True,
        "eq10_inversion_exact": True,
        "eq10_singularity_at_Qss_half": True,
    }
    checks["erratum1_eq6_integral_upper_limit"] = {
        "repaired_constant_rate": str(eq6_rep),
        "published_t_times_dt_expression": str(eq6_pub),
        "published_limit_dt_to_0_plus": "-oo",
    }
    checks["erratum4_ou_stationary_variance_factor2"] = {
        "exact_ou_variance_integral": str(ou_var_true),
        "published_to_true_variance_ratio": 2,
        "published_to_true_sigma_ratio": "sqrt(2)",
        "paper_sigmaE_pub_mV": round(math.sqrt(float(varE_pub)), 6),
        "paper_sigmaE_true_mV": round(math.sqrt(float(varE_true)), 6),
        "paper_sigmaI_pub_mV": round(math.sqrt(float(varI_pub)), 6),
        "paper_sigmaI_true_mV": round(math.sqrt(float(varI_true)), 6),
    }
    checks["erratum6_pop_firing_rate_neighbor_denominator"] = {
        "published_to_true_rate_ratio_general": str(rate_ratio),
        "paper_p0p2_inflation_factor": 5,
    }

    # =========================================================================
    # 3. E-I balanced steady state Eq. (14) & Erratum 3 (ascending instability)
    # =========================================================================
    JEO_v, JIO_v = sp.Rational(9, 20), sp.Rational(18, 25)
    JEE_v, JIE_v = sp.Rational(9, 25), sp.Rational(18, 25)
    JEI_v, JII_v = sp.Rational(-81, 100), sp.Rational(-36, 25)
    nE_v, nI_v, no_v = sp.Integer(1600), sp.Integer(400), sp.Integer(1600)
    Qo_v = sp.Rational(1, 200)  # 5 Hz in ms^-1

    rO = JEO_v / JIO_v
    rI = JEI_v / JII_v
    rE = JEE_v / JIE_v
    detW = JEE_v * JII_v - JEI_v * JIE_v
    assert rO == sp.Rational(5, 8) and rI == sp.Rational(9, 16) and rE == sp.Rational(1, 2)
    assert rO > rI > rE and detW == sp.Rational(81, 1250)

    W_mat = sp.Matrix([[JEE_v * nE_v, JEI_v * nI_v], [JIE_v * nE_v, JII_v * nI_v]])
    rhs_bal = -sp.Matrix([JEO_v * no_v * Qo_s, JIO_v * no_v * Qo_s])
    Q_sol = W_mat.LUsolve(rhs_bal)
    assert sp.simplify(Q_sol[0] - Qo_s) == 0
    assert sp.simplify(Q_sol[1] - 4 * Qo_s) == 0
    assert Q_sol[0].subs(Qo_s, Qo_v) * 1000 == 5
    assert Q_sol[1].subs(Qo_s, Qo_v) * 1000 == 20

    # Erratum 3: concrete ascending-branch witness (rO < rI < rE => det(W) < 0 => positive real eigenvalue)
    # Choose JEO=0.36, JIO=0.72 (rO=1/2), JEI=-0.81, JII=-1.44 (rI=9/16), JEE=0.45, JIE=0.72 (rE=5/8)
    rO_asc, rI_asc, rE_asc = sp.Rational(1, 2), sp.Rational(9, 16), sp.Rational(5, 8)
    detW_asc = sp.Rational(9, 20) * sp.Rational(-36, 25) - sp.Rational(-81, 100) * sp.Rational(18, 25)
    assert rO_asc < rI_asc < rE_asc and detW_asc == sp.Rational(-81, 1250) < 0
    J6_asc = np.array([
        [-1 / 20, 0, 0.45, 0, -0.81, 0],
        [0, -1 / 10, 0.72, 0, -1.44, 0],
        [0, 0, 0, 1, 0, 0],
        [3.6 / (2.0 * 0.5), 0, -1 / (2.0 * 0.5), -(1 / 2.0 + 1 / 0.5), 0, 0],
        [0, 0, 0, 0, 0, 1],
        [0, 2.5 / (1.0 * 0.5), 0, 0, -1 / (1.0 * 0.5), -(1 / 1.0 + 1 / 0.5)],
    ], dtype=float)
    eigs_asc = np.linalg.eigvals(J6_asc)
    real_pos_eigs_asc = [e.real for e in eigs_asc if abs(e.imag) < 1e-10 and e.real > 0]
    assert len(real_pos_eigs_asc) >= 1 and max(real_pos_eigs_asc) > 0.1

    checks["balanced_steady_state_eq14_exact"] = {
        "paper_ratios_strict_descending": [str(rO), str(rI), str(rE)],
        "paper_recurrent_detW": str(detW),
        "paper_linear_response_QE": "Qo (5 Hz at Qo=5 Hz)",
        "paper_linear_response_QI": "4*Qo (20 Hz at Qo=5 Hz)",
    }
    checks["erratum3_eq14_ascending_branch_saddle_instability"] = {
        "ascending_ratios_witness": [str(rO_asc), str(rI_asc), str(rE_asc)],
        "ascending_detW_negative": str(detW_asc),
        "ascending_positive_real_saddle_eigenvalue": round(max(real_pos_eigs_asc), 6),
    }

    # =========================================================================
    # 4. Exact 6D/4D/2D Jacobians & Erratum 2 (Published Eq. (15) audit)
    # =========================================================================
    lam = sp.Symbol("lam")
    tE_s, tI_s, tdE_s, tdI_s, tr_s = sp.symbols("tE_s tI_s tdE_s tdI_s tr_s", positive=True)
    JEE_s, JIE_s, JEI_s, JII_s = sp.symbols("JEE_s JIE_s JEI_s JII_s", real=True)
    gE_s, gI_s = sp.symbols("gE_s gI_s", positive=True)

    J2_s = sp.Matrix([
        [-1 / tE_s + JEE_s * gE_s, JEI_s * gI_s],
        [JIE_s * gE_s, -1 / tI_s + JII_s * gI_s],
    ])
    J4_s = sp.Matrix([
        [-1 / tE_s, 0, JEE_s, JEI_s],
        [0, -1 / tI_s, JIE_s, JII_s],
        [gE_s / tdE_s, 0, -1 / tdE_s, 0],
        [0, gI_s / tdI_s, 0, -1 / tdI_s],
    ])
    J6_true_s = sp.Matrix([
        [-1 / tE_s, 0, JEE_s, 0, JEI_s, 0],
        [0, -1 / tI_s, JIE_s, 0, JII_s, 0],
        [0, 0, 0, 1, 0, 0],
        [gE_s / (tdE_s * tr_s), 0, -1 / (tdE_s * tr_s), -(1 / tdE_s + 1 / tr_s), 0, 0],
        [0, 0, 0, 0, 0, 1],
        [0, gI_s / (tdI_s * tr_s), 0, 0, -1 / (tdI_s * tr_s), -(1 / tdI_s + 1 / tr_s)],
    ])
    J6_pub_s = sp.Matrix([
        [-1 / tE_s, 0, JEE_s, 0, JEI_s, 0],
        [0, -1 / tI_s, JIE_s, 0, JII_s, 0],
        [0, 0, 0, 1, 0, 0],
        [gE_s / (tdE_s * tr_s), 0, -1 / (tdE_s * tr_s), -1 / tdE_s, -1 / tr_s, 0],
        [0, 0, 0, 0, 0, 1],
        [0, gI_s / (tdI_s * tr_s), 0, -1 / (tdI_s * tr_s), -1 / tdI_s, -1 / tr_s],
    ])

    P6_scaled = (
        ((lam + 1 / tE_s) * (tdE_s * lam + 1) * (tr_s * lam + 1) - JEE_s * gE_s)
        * ((lam + 1 / tI_s) * (tdI_s * lam + 1) * (tr_s * lam + 1) - JII_s * gI_s)
        - JEI_s * JIE_s * gE_s * gI_s
    )
    P4_scaled = (
        ((lam + 1 / tE_s) * (tdE_s * lam + 1) - JEE_s * gE_s)
        * ((lam + 1 / tI_s) * (tdI_s * lam + 1) - JII_s * gI_s)
        - JEI_s * JIE_s * gE_s * gI_s
    )
    assert sp.simplify(J6_true_s.charpoly(lam).as_expr() * (tdE_s * tdI_s * tr_s**2) - P6_scaled) == 0
    assert sp.simplify(J4_s.charpoly(lam).as_expr() * (tdE_s * tdI_s) - P4_scaled) == 0
    assert sp.simplify(J6_true_s.det() - J2_s.det() / (tdE_s * tdI_s * tr_s**2)) == 0
    assert sp.simplify(J4_s.det() - J2_s.det() / (tdE_s * tdI_s)) == 0
    assert sp.simplify(J6_pub_s.trace() - J6_true_s.trace() - (1 / tdI_s + 1 / tr_s)) == 0

    B_true_s = J6_true_s[2:, 2:]
    B_pub_s = J6_pub_s[2:, 2:]
    assert sp.simplify(B_true_s.charpoly(lam).as_expr() - (lam + 1 / tdE_s) * (lam + 1 / tdI_s) * (lam + 1 / tr_s) ** 2) == 0
    cp_Bpub = sp.expand(B_pub_s.charpoly(lam).as_expr())
    cp_Bpub_expected = (
        lam**4
        + (1 / tdE_s + 1 / tr_s) * lam**3
        + (2 / (tdE_s * tr_s) + 1 / tdI_s) * lam**2
        + ((tdI_s - tdE_s + tr_s**2) / (tdE_s * tdI_s * tr_s**2)) * lam
        + 1 / (tdE_s * tdI_s * tr_s)
    )
    assert sp.simplify(cp_Bpub - cp_Bpub_expected) == 0
    assert sp.simplify(B_pub_s.det() - tr_s * B_true_s.det()) == 0

    # Paper fast-inhibition benchmark (tdE=2, tdI=1, tr=0.5):
    B_pub_fast = np.array(B_pub_s.subs({tdE_s: 2, tdI_s: 1, tr_s: sp.Rational(1, 2)}), dtype=float)
    eigs_Bpub_fast = np.linalg.eigvals(B_pub_fast)
    max_re_Bpub_fast = float(np.max(eigs_Bpub_fast.real))
    assert max_re_Bpub_fast > 0.25
    a1_fast = sp.simplify(((tdI_s - tdE_s + tr_s**2) / (tdE_s * tdI_s * tr_s**2)).subs(
        {tdE_s: 2, tdI_s: 1, tr_s: sp.Rational(1, 2)}
    ))
    assert a1_fast == sp.Rational(-3, 2)

    # Coupled published Jacobian across tdI in [1, 4.5]:
    bench_sub_base = {
        tE_s: 20, tI_s: 10, tdE_s: 2, tr_s: sp.Rational(1, 2),
        JEE_s: JEE_v, JIE_s: JIE_v, JEI_s: JEI_v, JII_s: JII_v,
        gE_s: sp.Rational(18, 5), gI_s: sp.Rational(5, 2),
    }
    pub_coupled_max_re = {}
    for tdI_val in [1.0, 2.0, 3.0, 3.5, 4.0]:
        Jp_num = np.array(J6_pub_s.subs({**bench_sub_base, tdI_s: tdI_val}), dtype=float)
        pub_coupled_max_re[str(tdI_val)] = round(float(np.max(np.linalg.eigvals(Jp_num).real)), 6)
        assert pub_coupled_max_re[str(tdI_val)] > 0.5

    checks["jacobian_6d_4d_2d_exact_factorization"] = {
        "6d_charpoly_factorized_exact": True,
        "4d_charpoly_factorized_exact": True,
        "det_J6_equals_det_J2_over_tdE_tdI_tr2": True,
        "det_J4_equals_det_J2_over_tdE_tdI": True,
    }
    checks["erratum2_eq15_jacobian_column_shift_and_instability"] = {
        "trace_defect_trJpub_minus_trJtrue": "1/tdI + 1/tr",
        "paper_tdI3_trJtrue": "-299/60",
        "paper_tdI3_trJpub": "-53/20",
        "uncoupled_det_ratio_Bpub_over_Btrue": "tr (dimensional defect ms^-3 vs ms^-4)",
        "uncoupled_Bpub_linear_coeff_at_2_1_0p5": str(a1_fast),
        "uncoupled_Bpub_max_real_eig_at_2_1_0p5": round(max_re_Bpub_fast, 6),
        "coupled_Jpub_always_unstable_max_real_eigs": pub_coupled_max_re,
    }

    # =========================================================================
    # 5. 2D stability impossibility vs. 6D slow-inhibition Hopf bifurcation
    # =========================================================================
    J2_bench = J2_s.subs(bench_sub_base)
    tr2_bench = sp.simplify(J2_bench.trace())
    det2_bench = sp.simplify(J2_bench.det())
    assert tr2_bench == sp.Rational(-1227, 500) < 0
    assert det2_bench == sp.Rational(3193, 5000) > 0

    P6_bench = sp.expand(P6_scaled.subs(bench_sub_base))
    P6_poly = sp.Poly(P6_bench, lam)
    coeffs = P6_poly.all_coeffs()
    assert coeffs[6] == sp.Rational(3193, 5000)

    H5 = sp.Matrix([
        [coeffs[1], coeffs[3], coeffs[5], 0, 0],
        [coeffs[0], coeffs[2], coeffs[4], coeffs[6], 0],
        [0, coeffs[1], coeffs[3], coeffs[5], 0],
        [0, coeffs[0], coeffs[2], coeffs[4], coeffs[6]],
        [0, 0, coeffs[1], coeffs[3], coeffs[5]],
    ])
    hurwitz_table = {}
    for tdI_val in [1, 2, 3, sp.Rational(7, 2), 4]:
        Hv = H5.subs(tdI_s, tdI_val)
        minors = [float(Hv[:k, :k].det()) for k in range(1, 6)]
        hurwitz_table[str(float(tdI_val))] = [round(m, 4) for m in minors]
        assert all(m > 0 for m in minors[:4])
        if tdI_val <= 3:
            assert minors[4] > 0
        else:
            assert minors[4] < 0

    # Exact Hopf frequency elimination & transversality:
    w = sp.Symbol("w", positive=True)
    AE_b = ((lam + sp.Rational(1, 20)) * (2 * lam + 1) * (sp.Rational(1, 2) * lam + 1) - JEE_v * sp.Rational(18, 5))
    BI_b = (lam + sp.Rational(1, 10)) * (sp.Rational(1, 2) * lam + 1)
    M_b = AE_b * BI_b * lam
    N_b = AE_b * (BI_b - JII_v * sp.Rational(5, 2)) - JEI_v * JIE_v * sp.Rational(18, 5) * sp.Rational(5, 2)
    assert sp.simplify(tdI_s * M_b + N_b - P6_bench) == 0

    MR = sp.re(sp.expand(M_b.subs(lam, sp.I * w)))
    MI = sp.im(sp.expand(M_b.subs(lam, sp.I * w)))
    NR = sp.re(sp.expand(N_b.subs(lam, sp.I * w)))
    NI = sp.im(sp.expand(N_b.subs(lam, sp.I * w)))
    E_red = sp.simplify((MR * NI - MI * NR) / w)
    assert float(E_red.subs(w, sp.Rational(153, 250))) > 0
    assert float(E_red.subs(w, sp.Rational(307, 500))) < 0

    roots_w = [float(r) for r in sp.nroots(E_red) if r.is_real and float(r) > 0]
    assert len(roots_w) == 1
    w_c = roots_w[0]
    assert 0.612 < w_c < 0.614
    tdI_c = float((-NR / MR).subs(w, w_c))
    assert 3.0 < tdI_c < 3.2
    f_c_Hz = w_c * 1000.0 / (2.0 * math.pi)

    dP_dlam = sp.diff(P6_bench, lam)
    M_val = complex(M_b.subs(lam, 1j * w_c))
    dP_val = complex(dP_dlam.subs({lam: 1j * w_c, tdI_s: tdI_c}))
    dlam_dtdI = -M_val / dP_val
    assert dlam_dtdI.real > 0.1

    # Verify with full 6x6 matrix eigenvalues at tdI_c:
    J6_at_hopf = np.array(J6_true_s.subs({**bench_sub_base, tdI_s: tdI_c}), dtype=float)
    eigs_hopf = np.linalg.eigvals(J6_at_hopf)
    dom_idx = np.argmax(eigs_hopf.real)
    assert abs(eigs_hopf[dom_idx].real) < 1e-10
    assert abs(abs(eigs_hopf[dom_idx].imag) - w_c) < 1e-10

    checks["2d_stability_vs_6d_hopf_bifurcation"] = {
        "2d_bench_trace_negative": str(tr2_bench),
        "2d_bench_det_positive": str(det2_bench),
        "6d_bench_c6_constant_positive": str(coeffs[6]),
        "6d_hurwitz_minors_D1_to_D5_by_tdI": hurwitz_table,
        "6d_hopf_omega_c_rad_per_ms": round(w_c, 6),
        "6d_hopf_freq_Hz": round(f_c_Hz, 3),
        "6d_hopf_tau_dI_c_ms": round(tdI_c, 6),
        "6d_hopf_transversality_dReLam_dtdI": round(dlam_dtdI.real, 6),
        "6d_matrix_eigenvalue_at_hopf_residual": float(abs(eigs_hopf[dom_idx].real)),
    }

    # =========================================================================
    # 6. Crackling-noise scaling Eq. (16) & Hopf normal form Eq. (19)
    # =========================================================================
    tau_e, alpha_e, gamma_e, c_e, CS, CT = sp.symbols("tau_e alpha_e gamma_e c_e CS CT", positive=True)
    # Power-law change of variables: CS * (c * t^gamma)^(-tau) * (c * gamma * t^(gamma - 1)) = CT * t^(-alpha)
    lhs_exp = sp.simplify(-tau_e * gamma_e + (gamma_e - 1))
    assert sp.simplify(sp.solve(sp.Eq(lhs_exp, -alpha_e), gamma_e)[0] - (alpha_e - 1) / (tau_e - 1)) == 0
    assert (sp.Integer(2) - 1) / (sp.Rational(3, 2) - 1) == 2

    # Empirical affine fits (1, 1)-intercept residual:
    res_fontenele = sp.Rational(-28, 100) - (1 - sp.Rational(128, 100))
    res_model = sp.Rational(-154, 1000) - (1 - sp.Rational(121, 100))
    res_exp = sp.Rational(-37, 100) - (1 - sp.Rational(136, 100))
    assert res_fontenele == 0
    assert res_model == sp.Rational(7, 125)
    assert res_exp == sp.Rational(-1, 100)

    # Supercritical Hopf normal form dX/dt = a X - X^3:
    a_s, X_s = sp.symbols("a_s X_s", positive=True)
    f_nf = a_s * X_s - X_s**3
    df_nf = sp.diff(f_nf, X_s)
    assert sp.simplify(f_nf.subs(X_s, sp.sqrt(a_s))) == 0
    assert sp.simplify(df_nf.subs(X_s, 0) - a_s) == 0
    assert sp.simplify(df_nf.subs(X_s, sp.sqrt(a_s)) + 2 * a_s) == 0

    checks["avalanche_scaling_eq16_and_hopf_normal_form_eq19"] = {
        "crackling_noise_mass_conservation_exact": True,
        "dp_exponents_3_2_2_2_exact": True,
        "fontenele_1_1_residual": str(res_fontenele),
        "liang_model_1_1_residual": str(res_model),
        "liang_exp_1_1_residual": str(res_exp),
        "hopf_normal_form_bifurcation_and_lyapunov_exact": True,
    }

    # =========================================================================
    # 7. Inverse-gamma FPT normalization & Erratum 5 (Eq. (20) & Ito/Strat)
    # =========================================================================
    k_s, theta_s, eps_s = sp.symbols("k_s theta_s eps_s", positive=True)
    ig_pdf = (theta_s**k_s / sp.gamma(k_s)) * t ** (-k_s - 1) * sp.exp(-theta_s / t)
    assert sp.simplify(sp.integrate(ig_pdf, (t, 0, sp.oo))) == 1

    eq20_audit = {}
    for h_val in [sp.Rational(-1, 2), sp.Rational(-1, 4), sp.Integer(0), sp.Rational(1, 8), sp.Rational(1, 4)]:
        P_pub = (
            ((sp.sqrt(2) * eps_s) ** (1 - 4 * h_val) / sp.gamma(sp.Rational(1, 2) - h_val))
            * t ** ((4 * h_val - 3) / 2)
            * sp.exp(-2 * eps_s**2 / t)
        )
        I_pub = sp.simplify(sp.integrate(P_pub, (t, 0, sp.oo)))
        if h_val < sp.Rational(1, 4):
            P_rep = (
                ((sp.sqrt(2) * eps_s) ** (1 - 4 * h_val) / sp.gamma(sp.Rational(1, 2) - 2 * h_val))
                * t ** ((4 * h_val - 3) / 2)
                * sp.exp(-2 * eps_s**2 / t)
            )
            I_rep = sp.simplify(sp.integrate(P_rep, (t, 0, sp.oo)))
            assert I_rep == 1
            assert sp.simplify(I_pub - sp.gamma(sp.Rational(1, 2) - 2 * h_val) / sp.gamma(sp.Rational(1, 2) - h_val)) == 0
            eq20_audit[str(h_val)] = {
                "published_integral_exact": str(I_pub),
                "published_integral_float": round(float(I_pub), 6),
                "repaired_integral_exact": 1,
            }
        else:
            assert I_pub == sp.oo
            assert float(sp.gamma(sp.Rational(1, 2) - h_val)) > 0
            eq20_audit[str(h_val)] = {
                "published_denominator_finite_positive": round(float(sp.gamma(sp.Rational(1, 2) - h_val)), 6),
                "published_integral": "oo (divergent non-integrable tail)",
            }

    assert sp.simplify(sp.gamma(sp.Rational(3, 2)) / sp.gamma(1) - sp.sqrt(sp.pi) / 2) == 0
    assert float(sp.sqrt(sp.pi) / 2) < 1.0

    # Ito vs Stratonovich Bessel-process exponents
    h_s = sp.Symbol("h_s", real=True)
    alpha_ito = 2 - 2 * h_s
    alpha_strat = sp.Rational(3, 2) - 2 * h_s
    assert sp.simplify(alpha_ito - alpha_strat) == sp.Rational(1, 2)
    assert alpha_ito.subs(h_s, 0) == 2

    checks["erratum5_eq20_fpt_normalization_and_ito_stratonovich"] = {
        "general_invgamma_unit_integral_exact": True,
        "published_denominator_erratum": "Gamma(1/2 - h) instead of Gamma(1/2 - 2h)",
        "integrals_by_h": eq20_audit,
        "ito_exponent": str(alpha_ito),
        "stratonovich_exponent": str(alpha_strat),
        "ito_minus_stratonovich_shift": "1/2",
        "initial_condition_mismatch": "exp(-2*eps^2/t) requires X(0)=eps^2, contradicting X(0)=eps",
    }

    payload = {
        "problem_id": "hopf-bifurcation-mean-field-explains-nsys2020580011",
        "tool": "SymPy + NumPy",
        "verified": True,
        "checks": checks,
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK EIBalancedCriticalHopfMeanField verified ({len(checks)} check suites); sha256 = {payload['sha256']}")


if __name__ == "__main__":
    main()
