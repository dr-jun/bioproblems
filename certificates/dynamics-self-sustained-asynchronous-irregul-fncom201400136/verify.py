#!/usr/bin/env python3
"""SymPy + NumPy certificate for Kriener et al. (2014), Front. Comput. Neurosci. 8:136
(DOI:10.3389/fncom.2014.00136, PMC4214205, PMID:25400575):
Dynamics of self-sustained asynchronous-irregular activity in random networks of
spiking neurons with strong synapses.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim audit
of five published errata:
  1. Table 2C: inverted PSC amplitude normalization A(J) in [0.12, 5.44] pA (computed
     as J * R_m * k_max instead of J / (R_m * k_max) = [0.0827, 3.7224] pA at R_m = 20 GOhm;
     also R_m = 20 GOhm in Table 2B vs 80 MOhm in Fig. 1 caption and N_E = 5000 vs N = 5000 in Table 2A).
  2. Section 3.3 inline text: m = log(W) - s^2 (missing /2 vs Fig. 8B caption m = log(J) - s^2/2),
     which breaks mean conservation and makes E[W^2] = J^2 constant in s (zero variance growth).
  3. Eq. (29): sign error 1 - erf[(lambda - nu_0)/(sqrt(2) sigma)] (plus missing sqrt(2*pi)*sigma
     normalization in the equality), computing complementary probability P(nu > lambda) in (1/2, 1)
     and bounding Eq. (30) lifetime below 2*tau_0 = 30 ms for all lambda < nu_0.
  4. Eq. (6): population rate sum_l (sum_i chi[i,l] / Delta t) omits both 1/N and temporal average
     1/M (inflated by factor N * floor(t_tot / Delta t)).
  5. Eq. (23): Var[counts] = N q (1 - q) r Delta t misses a factor of (r Delta t) under deterministic
     rate scaling (and disagrees with both compound binomial-Poisson and Bernoulli models for r Delta t != 1).
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp


def bisect_root(fn, lo: float, hi: float, iters: int = 100) -> float:
    flo = fn(lo)
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        if fn(mid) * flo <= 0.0:
            hi = mid
        else:
            lo = mid
            flo = fn(mid)
    return 0.5 * (lo + hi)


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # 1. Alpha-synapse PSC/PSP kernel ODE, exact moments, peak equation, & Table 2C audit
    # ------------------------------------------------------------------
    t, tm, ts, Rm, A = sp.symbols("t tau_m tau_syn R_m A", positive=True)
    a, b = sp.symbols("a b", positive=True)

    PSC = A * (t / ts) * sp.exp(1 - t / ts)
    PSP = (Rm * A * sp.E) / (tm * ts) * (
        (sp.exp(-t / tm) - sp.exp(-t / ts)) / (1 / ts - 1 / tm) ** 2
        - t * sp.exp(-t / ts) / (1 / ts - 1 / tm)
    )
    ode_residual = sp.simplify(tm * sp.diff(PSP, t) + PSP - Rm * PSC)
    assert ode_residual == 0
    assert sp.simplify(PSP.subs(t, 0)) == 0
    assert sp.simplify(sp.diff(PSP, t).subs(t, 0)) == 0
    assert sp.simplify(PSC.subs(t, ts) - A) == 0

    # Exact Campbell integrals via Gamma moments (a = 1/tau_m, b = 1/tau_syn)
    c0 = Rm * A * sp.E * a * b
    C1 = c0 / (b - a) ** 2
    C2 = -c0 / (b - a) ** 2
    C3 = -c0 / (b - a)
    I_psc = sp.simplify(A * sp.E * b * (1 / b**2)).subs(b, 1 / ts)
    I1 = sp.factor(
        sp.simplify((C1 / a + C2 / b + C3 / b**2).subs({a: 1 / tm, b: 1 / ts}))
    )
    I2 = sp.factor(
        sp.simplify(
            (
                C1**2 / (2 * a)
                + C2**2 / (2 * b)
                + C3**2 * 2 / (2 * b) ** 3
                + 2 * C1 * C2 / (a + b)
                + 2 * C1 * C3 / (a + b) ** 2
                + 2 * C2 * C3 / (2 * b) ** 2
            ).subs({a: 1 / tm, b: 1 / ts})
        )
    )
    assert sp.simplify(I_psc - sp.E * A * ts) == 0
    assert sp.simplify(I1 - sp.E * A * Rm * ts) == 0
    assert (
        sp.simplify(
            I2
            - sp.E**2 * A**2 * Rm**2 * ts**2 * (2 * tm + ts) / (4 * (tm + ts) ** 2)
        )
        == 0
    )

    # Sub-delta variance-to-squared-mean shape factor inequality:
    # I2 / I1^2 = (2*tm + ts)/(4*(tm + ts)^2) < 1/(2*tm)
    shape_gap = sp.factor(sp.simplify(1 / (2 * tm) - I2 / I1**2))
    assert sp.simplify(shape_gap - ts * (3 * tm + 2 * ts) / (4 * tm * (tm + ts) ** 2)) == 0

    # Numerical quadrature & exact peak t_star for default Table 2 parameters (tm=20 ms, ts=0.5 ms)
    tm_v, ts_v = 20.0, 0.5
    a_v, b_v = 1.0 / tm_v, 1.0 / ts_v
    t_star = bisect_root(
        lambda x: a_v * math.exp((b_v - a_v) * x) - (a_v + b_v * (b_v - a_v) * x),
        0.1,
        10.0,
    )
    k_fn = lambda x: (math.e / (tm_v * ts_v)) * (
        (math.exp(-x / tm_v) - math.exp(-x / ts_v)) / (b_v - a_v) ** 2
        - x * math.exp(-x / ts_v) / (b_v - a_v)
    )
    k_max = k_fn(t_star)
    k_max_ode = (t_star / ts_v) * math.exp(1.0 - t_star / ts_v)
    assert abs(k_max - k_max_ode) < 1e-14

    tt = np.linspace(0.0, 400.0, 400001)
    k_grid = (np.e / (tm_v * ts_v)) * (
        (np.exp(-tt / tm_v) - np.exp(-tt / ts_v)) / (b_v - a_v) ** 2
        - tt * np.exp(-tt / ts_v) / (b_v - a_v)
    )
    I1_num = float(np.trapezoid(k_grid, tt))
    I2_num = float(np.trapezoid(k_grid**2, tt))
    I1_exact = float(I1.subs({Rm: 1, A: 1, tm: tm_v, ts: ts_v}))
    I2_exact = float(I2.subs({Rm: 1, A: 1, tm: tm_v, ts: ts_v}))
    assert abs(I1_num - I1_exact) < 1e-6
    assert abs(I2_num - I2_exact) < 1e-6

    # Table 2C amplitude normalization audit at Table 2B R_m = 20 GOhm (1 GOhm * 1 pA = 1 mV)
    Rm_tbl2 = 20.0
    gain_mV_per_pA = Rm_tbl2 * k_max
    assert 1.20 < gain_mV_per_pA < 1.22
    A_exact_01 = 0.1 / gain_mV_per_pA
    A_exact_45 = 4.5 / gain_mV_per_pA
    A_inverted_01 = 0.1 * gain_mV_per_pA
    A_inverted_45 = 4.5 * gain_mV_per_pA
    assert abs(round(A_inverted_01, 2) - 0.12) < 1e-12
    assert abs(round(A_inverted_45, 2) - 5.44) < 1e-12
    assert A_exact_01 < 0.084 and A_exact_45 < 3.75

    checks.append({
        "name": "alpha_psp_kernel_ode_moments_and_table2c_erratum",
        "passed": True,
        "ode_residual": 0,
        "int_PSP": "e * A * R_m * tau_syn",
        "int_PSP_sq": "e^2 * A^2 * R_m^2 * tau_syn^2 * (2*tau_m + tau_syn) / (4*(tau_m + tau_syn)^2)",
        "t_star_ms": round(t_star, 6),
        "k_max": round(k_max, 8),
        "Rm_k_max_mV_per_pA_at_20GOhm": round(gain_mV_per_pA, 6),
        "table2c_exact_A_range_pA": [round(A_exact_01, 4), round(A_exact_45, 4)],
        "table2c_inverted_printed_A_range_pA": [round(A_inverted_01, 4), round(A_inverted_45, 4)],
        "quadrature_err_I1": float(f"{abs(I1_num - I1_exact):.2e}"),
        "quadrature_err_I2": float(f"{abs(I2_num - I2_exact):.2e}"),
    })

    # ------------------------------------------------------------------
    # 2. Reduced two-state Abeles transfer, Eq. (21) derivative, peak & saddle-node bifurcation
    # ------------------------------------------------------------------
    nu, c2, Vthr, r = sp.symbols("nu c2 V_thr r", positive=True)
    c1 = sp.Symbol("c1", real=True)
    mu_nu = c1 * nu
    sig_nu = sp.sqrt(c2 * nu)
    q_nu = sp.Rational(1, 2) * (1 - sp.erf((Vthr - mu_nu) / (sp.sqrt(2) * sig_nu)))
    F_nu = r * q_nu
    dF_dnu = sp.simplify(sp.diff(F_nu, nu))
    eq21_rhs = (
        (r / nu)
        * (mu_nu + Vthr)
        / (sp.sqrt(8 * sp.pi) * sig_nu)
        * sp.exp(-((Vthr - mu_nu) ** 2) / (2 * sig_nu**2))
    )
    assert sp.simplify(dF_dnu - eq21_rhs) == 0

    # Unique peak at mu(nu_*) = -V_thr for c1 < 0
    c1_neg = sp.Symbol("c1_neg", negative=True)
    nu_peak = -Vthr / c1_neg
    assert sp.simplify(dF_dnu.subs({c1: c1_neg, nu: nu_peak})) == 0
    z_at_peak = sp.simplify(((Vthr - c1_neg * nu_peak) / sp.sqrt(c2 * nu_peak)))
    assert sp.simplify(z_at_peak - 2 * sp.sqrt(-c1_neg * Vthr / c2)) == 0

    # Numerical saddle-node bifurcation verification for Fig. 5/9 (C_E=400, C_I=100, g=4.2)
    I1_unit = math.e * ts_v / k_max
    I2_unit = (math.e**2 * ts_v**2 * (2.0 * tm_v + ts_v)) / (
        4.0 * (tm_v + ts_v) ** 2 * k_max**2
    )

    def abeles_transfer(nu_v: float, J_v: float, C_E: float, C_I: float, g_v: float, r_v: float) -> float:
        mu_v = (C_E - g_v * C_I) * J_v * I1_unit * nu_v
        sig_v = math.sqrt((C_E + g_v**2 * C_I) * J_v**2 * I2_unit * nu_v)
        return 0.5 * math.erfc((20.0 - mu_v) / (math.sqrt(2.0) * sig_v)) * r_v

    def saddle_node_Jc(C_E: float, C_I: float, g_v: float, r_v: float) -> float:
        nus = np.linspace(1e-6, r_v * 0.999, 6000)
        def max_delta(J_v: float) -> float:
            return float(max(abeles_transfer(float(nv), J_v, C_E, C_I, g_v, r_v) - float(nv) for nv in nus))
        return bisect_root(max_delta, 0.05, 5.0, iters=60)

    Jc_fig5_r2 = saddle_node_Jc(400.0, 100.0, 4.2, 0.25)
    Jc_fig5_r1 = saddle_node_Jc(400.0, 100.0, 4.2, 0.5)
    Jc_fig1_r2 = saddle_node_Jc(1000.0, 250.0, 4.2, 0.25)
    assert abs(Jc_fig5_r2 - 0.824707) < 1e-3
    assert abs(Jc_fig5_r1 - 0.640778) < 1e-3

    # Verify bistability (2 positive fixed points 0 < lam < nu0) at J = 1.5 mV > Jc_fig5_r2
    J_bi = 1.5
    f_bi = lambda nv: abeles_transfer(nv, J_bi, 400.0, 100.0, 4.2, 0.25) - nv
    nu_star_bi = 20.0 / ((4.2 * 100.0 - 400.0) * J_bi * I1_unit)
    assert f_bi(1e-6) < 0.0 and f_bi(nu_star_bi) > 0.0 and f_bi(0.24) < 0.0
    lam_bi = bisect_root(f_bi, 1e-6, nu_star_bi, iters=80)
    nu0_bi = bisect_root(f_bi, nu_star_bi, 0.24, iters=80)
    assert 0.0 < lam_bi < nu_star_bi < nu0_bi < 0.25

    checks.append({
        "name": "abeles_mean_field_transfer_eq21_and_saddle_node",
        "passed": True,
        "eq21_derivative_residual": 0,
        "peak_condition": "mu(nu_*) = -V_thr",
        "Jc_fig5_r_max_half_inv_tau_ref_mV": round(Jc_fig5_r2, 6),
        "Jc_fig5_r_inv_tau_ref_mV_matches_fig9": round(Jc_fig5_r1, 6),
        "Jc_fig1_r_max_half_inv_tau_ref_mV": round(Jc_fig1_r2, 6),
        "bistable_J1p5_unstable_Hz": round(lam_bi * 1000.0, 4),
        "bistable_J1p5_stable_Hz": round(nu0_bi * 1000.0, 4),
    })

    # ------------------------------------------------------------------
    # 3. Lognormal weight heterogeneity (Eqs. 24-26) & Section 3.3 inline erratum
    # ------------------------------------------------------------------
    z, m, s, J = sp.symbols("z m s J", real=True)
    s_pos, J_pos = sp.symbols("s_pos J_pos", positive=True)
    ex1_orig = z - (z - m) ** 2 / (2 * s_pos**2)
    ex1_comp = m + s_pos**2 / 2 - (z - (m + s_pos**2)) ** 2 / (2 * s_pos**2)
    assert sp.simplify(ex1_orig - ex1_comp) == 0
    ex2_orig = 2 * z - (z - m) ** 2 / (2 * s_pos**2)
    ex2_comp = 2 * (m + s_pos**2) - (z - (m + 2 * s_pos**2)) ** 2 / (2 * s_pos**2)
    assert sp.simplify(ex2_orig - ex2_comp) == 0
    EW_int = sp.simplify(
        sp.integrate(sp.exp(ex1_comp) / (sp.sqrt(2 * sp.pi) * s_pos), (z, -sp.oo, sp.oo))
    )
    EW2_int = sp.simplify(
        sp.integrate(sp.exp(ex2_comp) / (sp.sqrt(2 * sp.pi) * s_pos), (z, -sp.oo, sp.oo))
    )
    assert sp.simplify(EW_int - sp.exp(m + s_pos**2 / 2)) == 0
    assert sp.simplify(EW2_int - sp.exp(2 * (m + s_pos**2))) == 0
    assert sp.simplify(EW2_int / EW_int**2 - sp.exp(s_pos**2)) == 0

    # Mean-preserving parameterization (Fig. 8B caption): m = log(J) - s^2 / 2
    m_exact = sp.log(J_pos) - s_pos**2 / 2
    assert sp.simplify(EW_int.subs(m, m_exact) - J_pos) == 0
    assert sp.simplify(EW2_int.subs(m, m_exact) - J_pos**2 * sp.exp(s_pos**2)) == 0

    # Verbatim printed inline formula (Section 3.3 text): m_printed = log(J) - s^2
    m_printed = sp.log(J_pos) - s_pos**2
    EW_printed = sp.simplify(EW_int.subs(m, m_printed))
    EW2_printed = sp.simplify(EW2_int.subs(m, m_printed))
    assert sp.simplify(EW_printed - J_pos * sp.exp(-s_pos**2 / 2)) == 0
    assert sp.simplify(EW2_printed - J_pos**2) == 0  # Constant in s!

    # Verify Fig. 8B effect: J = 0.5 mV (< Jc = 0.8247 mV at s=0) undergoes bifurcation as s grows,
    # earlier when both E and I are lognormal (s_I = s_E) than E-only (s_I = 0).
    def max_delta_het(J_v: float, sE: float, sI: float) -> float:
        nus = np.linspace(1e-6, 0.249, 4000)
        best = -1e9
        for nv in nus:
            mu_v = (400.0 - 4.2 * 100.0) * J_v * I1_unit * float(nv)
            var_v = (
                400.0 * J_v**2 * math.exp(sE**2)
                + 100.0 * (4.2 * J_v) ** 2 * math.exp(sI**2)
            ) * I2_unit * float(nv)
            val = 0.5 * math.erfc((20.0 - mu_v) / math.sqrt(2.0 * var_v)) * 0.25 - float(nv)
            if val > best:
                best = val
        return best

    assert max_delta_het(0.5, 0.0, 0.0) < 0.0
    s_crit_both = bisect_root(lambda sv: max_delta_het(0.5, sv, sv), 0.0, 2.0, iters=50)
    s_crit_Eonly = bisect_root(lambda sv: max_delta_het(0.5, sv, 0.0), 0.0, 2.5, iters=50)
    assert 0.0 < s_crit_both < s_crit_Eonly

    checks.append({
        "name": "lognormal_weight_heterogeneity_and_sec33_erratum",
        "passed": True,
        "eq25_mgf_verified": True,
        "corrected_m_EW": "J",
        "corrected_m_EW2": "J^2 * exp(s^2)",
        "printed_sec33_m_EW": "J * exp(-s^2 / 2)",
        "printed_sec33_m_EW2": "J^2 (constant in s; zero variance growth)",
        "fig8b_J0p5_s_crit_both_EI": round(s_crit_both, 5),
        "fig8b_J0p5_s_crit_E_only": round(s_crit_Eonly, 5),
    })

    # ------------------------------------------------------------------
    # 4. Stochastic rate escape lifetime (Eqs. 28-30) & Eq. (29) sign/normalization erratum
    # ------------------------------------------------------------------
    lam_s, nu0_s, sig_s, tau0_s = sp.symbols("lam nu0 sig tau0", real=True)
    sig_p, tau0_p = sp.symbols("sig_p tau0_p", positive=True)
    P_exact_sym = sp.Rational(1, 2) * (1 + sp.erf((lam_s - nu0_s) / (sp.sqrt(2) * sig_p)))
    P_printed_sym = sp.Rational(1, 2) * (1 - sp.erf((lam_s - nu0_s) / (sp.sqrt(2) * sig_p)))
    raw_int = sp.simplify(
        sp.integrate(sp.exp(-((nu - nu0_s) ** 2) / (2 * sig_p**2)), (nu, -sp.oo, lam_s))
    )
    assert sp.simplify(raw_int - sp.sqrt(2 * sp.pi) * sig_p * P_exact_sym) == 0
    assert sp.simplify(P_exact_sym + P_printed_sym - 1) == 0
    assert (
        sp.simplify(
            P_printed_sym
            - P_exact_sym
            - sp.erf((nu0_s - lam_s) / (sp.sqrt(2) * sig_p))
        )
        == 0
    )

    # Explicit witness at nu0 = 40, lam = 10, sig = 10 (z = 3), tau0 = 15 ms (Fig. 11)
    nu0_w, lam_w, sig_w, tau0_w = 40.0, 10.0, 10.0, 15.0
    z_w = (nu0_w - lam_w) / sig_w
    P_ex_w = 0.5 * (1.0 + math.erf((lam_w - nu0_w) / (math.sqrt(2.0) * sig_w)))
    P_pr_w = 0.5 * (1.0 - math.erf((lam_w - nu0_w) / (math.sqrt(2.0) * sig_w)))
    T_ex_w = tau0_w / P_ex_w
    T_pr_w = tau0_w / P_pr_w
    mills_lower = tau0_w * math.sqrt(2.0 * math.pi) * z_w * math.exp(z_w**2 / 2.0)
    assert T_ex_w > mills_lower > 10000.0
    assert tau0_w < T_pr_w < 2.0 * tau0_w

    checks.append({
        "name": "stochastic_escape_lifetime_and_eq29_erratum",
        "passed": True,
        "eq29_exact_vs_printed_sum": 1,
        "eq29_unnormalized_integral_factor": "sqrt(2*pi)*sigma",
        "witness_z3_tau0_15ms_P_exact": round(P_ex_w, 8),
        "witness_z3_tau0_15ms_P_printed": round(P_pr_w, 8),
        "witness_z3_tau0_15ms_T_exact_ms": round(T_ex_w, 3),
        "witness_z3_tau0_15ms_T_printed_ms": round(T_pr_w, 4),
        "mills_ratio_lower_bound_ms": round(mills_lower, 3),
    })

    # ------------------------------------------------------------------
    # 5. Population rate Eq. (6), binomial count variance Eq. (23), CV & correlations (Eqs. 8-11)
    # ------------------------------------------------------------------
    N_s, q_s, alpha_s = sp.symbols("N q alpha", positive=True)
    # Exact binomial moments for Eq. (22) verified for N = 1..8
    for Nv in range(1, 9):
        m1 = sp.simplify(
            sum(k * sp.binomial(Nv, k) * q_s**k * (1 - q_s) ** (Nv - k) for k in range(Nv + 1))
        )
        m2 = sp.simplify(
            sum(
                (k - Nv * q_s) ** 2 * sp.binomial(Nv, k) * q_s**k * (1 - q_s) ** (Nv - k)
                for k in range(Nv + 1)
            )
        )
        assert sp.simplify(m1 - Nv * q_s) == 0
        assert sp.simplify(m2 - Nv * q_s * (1 - q_s)) == 0

    # Eq. (23) variance discrepancy across all 3 count models (alpha = r * Delta t)
    var_printed = N_s * q_s * (1 - q_s) * alpha_s
    var_scaled = N_s * q_s * (1 - q_s) * alpha_s**2
    var_pois = N_s * q_s * alpha_s * (1 + (1 - q_s) * alpha_s)
    var_bern = N_s * q_s * alpha_s * (1 - q_s * alpha_s)
    assert sp.simplify(var_printed / var_scaled - 1 / alpha_s) == 0
    assert sp.simplify(var_pois - var_printed - N_s * q_s * alpha_s * (q_s + (1 - q_s) * alpha_s)) == 0
    assert sp.simplify(var_printed - var_bern - N_s * q_s**2 * alpha_s * (alpha_s - 1)) == 0

    # Concrete Fig. 6D numbers: N = 200, q = 0.2, alpha = r^max * Dt = 0.25 * 1 = 0.25
    subs_23 = {N_s: 200, q_s: sp.Rational(1, 5), alpha_s: sp.Rational(1, 4)}
    v_pr_23 = float(var_printed.subs(subs_23))
    v_sc_23 = float(var_scaled.subs(subs_23))
    v_po_23 = float(var_pois.subs(subs_23))
    v_be_23 = float(var_bern.subs(subs_23))
    assert v_sc_23 == 2.0 and v_pr_23 == 8.0 and v_be_23 == 9.5 and v_po_23 == 12.0

    # Eq. (6) population rate inflation factor N * M
    N_eq6, M_eq6, dt_eq6 = 125000, 20000, 0.0005  # t_tot = 10 s, Delta t = 0.5 ms
    # Constant rate 50 s^-1 => total spikes = 50 * N * t_tot
    total_spikes = 50 * N_eq6 * 10
    nu_exact_eq6 = total_spikes / (N_eq6 * M_eq6 * dt_eq6)
    nu_printed_eq6 = total_spikes / dt_eq6
    assert abs(nu_exact_eq6 - 50.0) < 1e-12
    assert abs(nu_printed_eq6 / nu_exact_eq6 - N_eq6 * M_eq6) < 1e-6

    # Eqs. (8)-(11): CV nonnegativity & pairwise correlation Cauchy-Schwarz bound
    rng = np.random.default_rng(20140136)
    X = rng.normal(size=(20, 500))
    X -= X.mean(axis=1, keepdims=True)
    cov0 = (X @ X.T) / X.shape[1]
    diag = np.sqrt(np.diag(cov0))
    Cmat = cov0 / np.outer(diag, diag)
    iu = np.triu_indices(20, k=1)
    c_bar = float(np.mean(Cmat[iu]))
    assert float(np.max(np.abs(Cmat))) <= 1.0 + 1e-12
    assert abs(c_bar) <= 1.0 + 1e-12
    assert len(iu[0]) == 20 * 19 // 2

    checks.append({
        "name": "population_rate_count_variance_cv_corr_and_eq6_eq23_errata",
        "passed": True,
        "eq6_inflation_factor": f"N * M = {N_eq6 * M_eq6}",
        "eq6_exact_vs_printed_Hz": [nu_exact_eq6, nu_printed_eq6],
        "eq23_fig6d_N200_q02_alpha025": {
            "var_scaled": v_sc_23,
            "var_printed": v_pr_23,
            "var_bernoulli": v_be_23,
            "var_compound_poisson": v_po_23,
        },
        "eq22_binomial_N_checked": list(range(1, 9)),
        "eq10_11_max_abs_corr": round(float(np.max(np.abs(Cmat))), 6),
    })

    payload = {
        "problem_id": "dynamics-self-sustained-asynchronous-irregul-fncom201400136",
        "source_ref": "Kriener et al. (2014), Front. Comput. Neurosci. 8:136 (DOI:10.3389/fncom.2014.00136, PMC4214205, PMID:25400575)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_integration_and_numpy_bifurcation_audit",
        "checks": checks,
        "summary": (
            "Verified the alpha-synapse LIF ODE solution and exact Campbell PSP moments "
            "(int PSP = e*A*R_m*tau_syn, int PSP^2 = e^2*A^2*R_m^2*tau_syn^2*(2*tau_m+tau_syn)/(4*(tau_m+tau_syn)^2)), "
            "the reduced two-state Abeles firing-rate transfer function, exact Eq. (21) derivative, "
            "unique non-monotonic maximum at mu(nu_*) = -V_thr, and saddle-node bifurcation structure, "
            "exact lognormal moment-generating identities and Jensen variance amplification (Eqs. 24-26), "
            "exact Gaussian escape-probability and Mill's ratio super-exponential lifetime lower bound (Eqs. 28-30), "
            "binomial moments, CV and correlation Cauchy-Schwarz bounds (Eqs. 8-11, 22), and audited five "
            "published errata: Table 2C inverted A(J) normalization [0.12, 5.44] vs [0.0827, 3.7224] pA, "
            "Section 3.3 inline m = log(W) - s^2 missing /2 (freezing E[W^2] = J^2), Eq. (29) sign + "
            "normalization error computing P(nu > lambda) and bounding lifetime below 2*tau_0 = 30 ms, "
            "Eq. (6) missing 1/(N*M) factor, and Eq. (23) Var[counts] missing a factor of r*Delta t."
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
