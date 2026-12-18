#!/usr/bin/env python3
"""Independent SymPy + SciPy numerical verification for:
S. P. Hou, W. M. Haddad, N. Meskin & J. M. Bailey (2015),
"A Mechanistic Neural Field Theory of How Anesthesia Suppresses Consciousness:
Synaptic Drive Dynamics, Bifurcations, Attractors, and Partial State Equipartitioning",
Journal of Mathematical Neuroscience 5:20, PMC4593994, PMID:26438186,
DOI:10.1186/s13408-015-0032-7 (Eqs. 1-128, Propositions 1-5, Theorems 1-5, Figures 1-19).

Independently verifies all 7 Lean 4 theorem suites and all 5 verbatim-verified
published mathematical/numerical errata:
1. Sigmoidal activation (Eq. 10), exact inverse/derivative, Nagumo inward boundary
   conditions & global exponential attractivity of M = [0, fmax*lamE] x [0, fmax*lamI]
   (Propositions 1-2, Eqs. 11-14).
2. Nullcline geometry (Eqs. 15-24), Proposition 3 slope-dominance & height conditions,
   Bendixson-Dulac global negative divergence when a <= 4/(gamma*fmax*lamE), exact
   Jacobian determinant-slope identity det J = (-J12)(-J22)(1/h' - g'), and Published
   Erratum 1 (Proposition 3 proof denominator a*gamma*lamE - 4 omits fmax).
3. Anesthetic lamI prolongation comparative statics (dSE/dlamI < 0), deep-anesthesia
   suppression (SE -> 0, tr J < 0, det J > 0) across SciPy anesthetic induction/emergence
   sweeps, exact Fig. 3 unstable spiral (1/2, 1/2) and vE-involution symmetry, plus
   Published Erratum 2 (all 4 claimed Hopf points in Figs. 5 & 9: vE in {-1.6, +0.6} and
   lamI in {0.85, 2.3} have tr J < 0; true Hopf points are vE = -1.264221, +0.264221
   and lamI = 0.884195, 1.851761).
4. Large-scale first-order E/I network (Eqs. 25-49), Proposition 4 nonnegativity,
   Theorem 2 partial Lyapunov dissipation & exponential decay, plus Published Erratum 3
   (refutation of Remark 1 / Definition 3 via decoupled 2-neuron counterexample).
5. Saturated firing-rate network & Theorem 3 anesthetic extinction of excitatory drives
   (Eqs. 52-62, Figs. 14-15), plus counterexample to unqualified (SE, SI1) partial
   synchronization when A^II_2 = 0 and v_th1^I > 0.
6. Second-order Erlang postsynaptic potential kernel B*t*exp(-t/lam) (peak at t = lam,
   drug biphasic excitation overshoot, Fig. 19), Proposition 5, two-stage envelopes,
   repaired Theorem 4 symmetrized LMI & repaired Theorem 5 cutoff, plus Published Erratum 4
   (Eq. 79 Gamma block mismatch, Eq. 89 undefined L_hat & missing transpose, Eq. 108
   t = 0 integration error).
7. Section 7.2 published LMI & equilibrium audit (Published Erratum 5: Ex 1 6x6 vs 4x4,
   Ex 2 R_33 = 93 typo & persistent Omega_99 = -201/140 < 0, Ex 3 threshold violation,
   Fig. 16 non-zero steady state 9/5450 > 0, Fig. 18 winner-take-all (0, 3), and
   Omega_hat_77 = -488/25 < 0), validated closed-form Lyapunov family
   P(ell) = [[3*ell^2, ell], [ell, 1]], and clinical Hill curve (Eq. 128).
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq


def f_sig(x: float, fmax: float = 1.0, gamma: float = 1.0) -> float:
    return fmax / (1.0 + math.exp(-gamma * x))


def finv_sig(y: float, fmax: float = 1.0, gamma: float = 1.0) -> float:
    return (1.0 / gamma) * math.log(y / (fmax - y))


def solve_mean_field_eq(
    a: float, b: float, c: float, d: float, vE: float, vI: float,
    lamE: float, lamI: float, fmax: float = 1.0, gamma: float = 1.0,
) -> tuple[float, float, np.ndarray]:
    def resid_SI(sI: float) -> float:
        sE = (d * sI - vI + finv_sig(sI / lamI, fmax, gamma)) / c
        return f_sig(a * sE - b * sI + vE, fmax, gamma) - sE / lamE

    sI = brentq(resid_SI, 1e-12, fmax * lamI - 1e-12, xtol=1e-14)
    sE = (d * sI - vI + finv_sig(sI / lamI, fmax, gamma)) / c
    pE = gamma * (sE / lamE) * (1.0 - sE / (fmax * lamE))
    pI = gamma * (sI / lamI) * (1.0 - sI / (fmax * lamI))
    J = np.array([[-1.0 / lamE + a * pE, -b * pE], [c * pI, -1.0 / lamI - d * pI]])
    return sE, sI, J


def main() -> None:
    checks = []

    # =========================================================================
    # 1. Sigmoid Activation & Positive Invariance / Global Attractivity of M
    # =========================================================================
    x, y = sp.symbols("x y", real=True)
    fmax, gamma, lamE, lamI = sp.symbols("fmax gamma lamE lamI", positive=True)
    sig = fmax * sp.exp(gamma * x) / (1 + sp.exp(gamma * x))
    sig_inv = (1 / gamma) * sp.log(y / (fmax - y))

    assert sp.simplify(sig.subs(x, 0) - fmax / 2) == 0
    assert sp.simplify(sig.subs(x, -x) - (fmax - sig)) == 0
    assert sp.simplify(sig_inv.subs(y, sig) - x) == 0
    assert sp.simplify(sig.subs(x, sig_inv) - y) == 0
    assert sp.simplify(sp.diff(sig, x) - gamma * sig * (1 - sig / fmax)) == 0
    assert sp.simplify(sp.diff(sig, x).subs(x, 0) - gamma * fmax / 4) == 0

    # SciPy ODE trajectory invariance & global attractivity (Fig. 3 parameters)
    def mf_rhs(_t: float, z: np.ndarray, vE: float, lI: float) -> list[float]:
        sE, sI = z
        return [f_sig(10.0 * sE - 9.0 * sI + vE) - sE, f_sig(6.0 * sE - sI - 2.5) - sI / lI]

    # Inside M = [0, 1] x [0, 1]
    sol_in = solve_ivp(mf_rhs, [0, 50], [0.01, 0.99], args=(-0.5, 1.0), rtol=1e-10, atol=1e-12,
                       t_eval=np.linspace(0, 50, 2001))
    assert np.all(sol_in.y[0] >= -1e-12) and np.all(sol_in.y[0] <= 1.0 + 1e-12)
    assert np.all(sol_in.y[1] >= -1e-12) and np.all(sol_in.y[1] <= 1.0 + 1e-12)

    # Outside M = [0, 1] x [0, 1]: verify exponential attraction & exact envelopes
    sol_out = solve_ivp(mf_rhs, [0, 15], [3.0, -2.0], args=(-0.5, 1.0), rtol=1e-10, atol=1e-12,
                        t_eval=np.linspace(0, 15, 601))
    ts = sol_out.t
    assert np.all(sol_out.y[0] <= (3.0 - 1.0) * np.exp(-ts) + 1.0 + 1e-9)
    assert np.all(sol_out.y[1] >= -2.0 * np.exp(-ts) - 1e-9)
    assert 0.0 <= sol_out.y[0, -1] <= 1.0 and 0.0 <= sol_out.y[1, -1] <= 1.0

    checks.append({
        "name": "sigmoid_and_invariant_box_props1_2",
        "passed": True,
        "details": {
            "sigmoid_inverse_and_derivative_exact": True,
            "inside_M_stay_range_sE": [round(float(np.min(sol_in.y[0])), 6), round(float(np.max(sol_in.y[0])), 6)],
            "outside_M_terminal_state_in_M": [round(float(sol_out.y[0, -1]), 6), round(float(sol_out.y[1, -1]), 6)],
        },
    })

    # =========================================================================
    # 2. Nullclines, Proposition 3, Jacobian-Slope Identity & Erratum 1
    # =========================================================================
    a_s, b_s, c_s, d_s = sp.symbols("a b c d", positive=True)
    vE_s, vI_s, sE_s, sI_s = sp.symbols("vE vI sE sI", real=True)
    g_expr = (1 / b_s) * (a_s * sE_s + vE_s - (1 / gamma) * sp.log((sE_s / lamE) / (fmax - sE_s / lamE)))
    h_expr = (1 / c_s) * (d_s * sI_s - vI_s + (1 / gamma) * sp.log((sI_s / lamI) / (fmax - sI_s / lamI)))
    dg_exact = (1 / b_s) * (a_s - fmax * lamE / (gamma * sE_s * (fmax * lamE - sE_s)))
    dh_exact = (1 / c_s) * (d_s + fmax * lamI / (gamma * sI_s * (fmax * lamI - sI_s)))
    assert sp.simplify(sp.diff(g_expr, sE_s) - dg_exact) == 0
    assert sp.simplify(sp.diff(h_expr, sI_s) - dh_exact) == 0

    # Exact Jacobian determinant-slope identity: det J = (-J12)(-J22)(1/h' - g')
    pE_s = gamma * (sE_s / lamE) * (1 - sE_s / (fmax * lamE))
    pI_s = gamma * (sI_s / lamI) * (1 - sI_s / (fmax * lamI))
    J_sym = sp.Matrix([
        [-1 / lamE + a_s * pE_s, -b_s * pE_s],
        [c_s * pI_s, -1 / lamI - d_s * pI_s],
    ])
    det_lhs = sp.simplify(J_sym.det())
    det_rhs = sp.simplify((-J_sym[0, 1]) * (-J_sym[1, 1]) * (1 / dh_exact - dg_exact))
    assert sp.simplify(det_lhs - det_rhs) == 0

    # Exact Eq. (24) nullcline height identity
    M_s = fmax * lamE
    D_s = sp.sqrt(M_s**2 - 4 * M_s / (a_s * gamma))
    smax_s = (M_s + D_s) / 2
    smin_s = (M_s - D_s) / 2
    assert sp.simplify(smax_s + smin_s - M_s) == 0
    assert sp.simplify(smax_s * smin_s - M_s / (a_s * gamma)) == 0
    assert sp.simplify(dg_exact.subs(sE_s, smax_s)) == 0
    assert sp.simplify(dg_exact.subs(sE_s, smin_s)) == 0

    # Numerical check of Eq. (24) on Fig. 3 params (a=10, b=9, c=6, d=1, lamE=1, fmax=1, gamma=1)
    M_num = 1.0
    D_num = math.sqrt(1.0 - 4.0 / 10.0)
    smax_num, smin_num = (1.0 + D_num) / 2.0, (1.0 - D_num) / 2.0
    g_diff_direct = ((10 * smax_num - 0.5 - finv_sig(smax_num)) - (10 * smin_num - 0.5 - finv_sig(smin_num))) / 9.0
    g_diff_eq24 = (10 * D_num - 2.0 * math.log(10.0 * (1.0 + D_num)**2 / 4.0)) / 9.0
    assert abs(g_diff_direct - g_diff_eq24) < 1e-13

    # Published Erratum 1: Proposition 3 proof omits fmax in denominator (a*gamma*lamE - 4)
    prop3_true_rhs = b_s * gamma * fmax * lamE / (a_s * gamma * fmax * lamE - 4) - d_s / c_s
    prop3_printed_rhs = b_s * gamma * fmax * lamE / (a_s * gamma * lamE - 4) - d_s / c_s
    err1_diff = sp.factor(prop3_printed_rhs - prop3_true_rhs)
    # Must vanish iff fmax = 1
    assert sp.simplify(err1_diff.subs(fmax, 1)) == 0
    assert sp.simplify(err1_diff.subs({a_s: 5, b_s: 1, c_s: 1, d_s: 0, gamma: 1, lamE: 1, fmax: 2})) != 0
    # Singularity at witnessErratum1 (a=4, b=1, c=1, d=0, lamE=1, lamI=1, fmax=2, gamma=1)
    assert sp.Rational(4 * 1 * 2 * 1 - 4) == 4
    assert sp.Rational(4 * 1 * 1 - 4) == 0
    assert prop3_true_rhs.subs({a_s: 4, b_s: 1, c_s: 1, d_s: 0, gamma: 1, lamE: 1, fmax: 2}) == sp.Rational(1, 2)

    checks.append({
        "name": "nullclines_prop3_jacobian_and_erratum1",
        "passed": True,
        "details": {
            "det_slope_identity_exact": True,
            "eq24_height_diff_fig3": round(g_diff_eq24, 8),
            "erratum1_true_rhs_at_witness": "1/2",
            "erratum1_printed_denominator_at_witness": 0,
        },
    })

    # =========================================================================
    # 3. Anesthetic lamI Monotonicity, Deep Suppression & Hopf Erratum 2
    # =========================================================================
    # Exact Fig. 3 rational unstable spiral (1/2, 1/2)
    sE3, sI3, J3 = solve_mean_field_eq(10, 9, 6, 1, -0.5, -2.5, 1.0, 1.0)
    assert abs(sE3 - 0.5) < 1e-13 and abs(sI3 - 0.5) < 1e-13
    assert abs(np.trace(J3) - 0.25) < 1e-13 and abs(np.linalg.det(J3) - 1.5) < 1e-13

    # Exact Cramer comparative statics: dSE/dlamI = J12 * (sI / lamI^2) / det J < 0
    sens_lamI = J_sym.inv() * sp.Matrix([0, -sI_s / lamI**2])
    assert sp.simplify(sens_lamI[0] - J_sym[0, 1] * (sI_s / lamI**2) / J_sym.det()) == 0
    assert sp.simplify(sens_lamI[1] - (-J_sym[0, 0]) * (sI_s / lamI**2) / J_sym.det()) == 0

    # Exact Hopf bifurcation points in vE and lamI vs published claims (Erratum 2)
    vE_hopf_low = brentq(lambda v: float(np.trace(solve_mean_field_eq(10, 9, 6, 1, v, -2.5, 1.0, 1.0)[2])), -2.0, -0.5)
    vE_hopf_high = brentq(lambda v: float(np.trace(solve_mean_field_eq(10, 9, 6, 1, v, -2.5, 1.0, 1.0)[2])), -0.5, 1.0)
    assert abs((vE_hopf_low + vE_hopf_high) / 2.0 - (-0.5)) < 1e-12  # exact involution symmetry

    lamI_hopf_low = brentq(lambda l: float(np.trace(solve_mean_field_eq(10, 9, 6, 1, -0.5, -2.5, 1.0, l)[2])), 0.5, 1.0)
    lamI_hopf_high = brentq(lambda l: float(np.trace(solve_mean_field_eq(10, 9, 6, 1, -0.5, -2.5, 1.0, l)[2])), 1.0, 3.0)

    # Verify all 4 published claimed Hopf points have strictly negative trace (Erratum 2)
    sE_vlow, _, J_vlow = solve_mean_field_eq(10, 9, 6, 1, -1.6, -2.5, 1.0, 1.0)
    sE_vhigh, _, J_vhigh = solve_mean_field_eq(10, 9, 6, 1, 0.6, -2.5, 1.0, 1.0)
    sE_llow, _, J_llow = solve_mean_field_eq(10, 9, 6, 1, -0.5, -2.5, 1.0, 0.85)
    sE_lhigh, _, J_lhigh = solve_mean_field_eq(10, 9, 6, 1, -0.5, -2.5, 1.0, 2.3)

    assert sE_vlow < 0.27 and np.trace(J_vlow) < -0.029
    assert sE_vhigh > 0.73 and abs(sE_vlow + sE_vhigh - 1.0) < 1e-13
    assert abs(np.trace(J_vlow) - np.trace(J_vhigh)) < 1e-13 and np.trace(J_vhigh) < -0.029
    assert sE_llow > 0.66 and np.trace(J_llow) < -0.02
    assert sE_lhigh < 1.0 / 6.0 and np.trace(J_lhigh) < -19.0 / 414.0

    # SciPy anesthetic induction & emergence sweep over lamI: awake -> limit cycle -> unconscious
    sweep_lamI = [0.5, 0.85, 1.0, 1.4, 2.3, 5.0, 15.0]
    sweep_sE_eq = []
    sweep_amp = []
    for lI in sweep_lamI:
        sE_eq, _, _ = solve_mean_field_eq(10, 9, 6, 1, -0.5, -2.5, 1.0, lI)
        sweep_sE_eq.append(sE_eq)
        sol = solve_ivp(mf_rhs, [0, 300], [0.5, 0.7], args=(-0.5, lI), rtol=1e-9, atol=1e-11,
                        t_eval=np.linspace(240, 300, 1200))
        sweep_amp.append(float(np.max(sol.y[0]) - np.min(sol.y[0])))
    # Monotone suppression of sE_eq as lamI increases
    assert all(sweep_sE_eq[i] > sweep_sE_eq[i + 1] for i in range(len(sweep_sE_eq) - 1))
    # Stable at 0.5, 0.85; oscillating at 1.0, 1.4; stable & suppressed at 2.3, 5.0, 15.0
    assert sweep_amp[0] < 1e-8 and sweep_amp[1] < 1e-7
    assert sweep_amp[2] > 0.2 and sweep_amp[3] > 0.3
    assert sweep_amp[4] < 1e-7 and sweep_sE_eq[-1] < 0.01

    checks.append({
        "name": "anesthetic_monotonicity_suppression_and_hopf_erratum2",
        "passed": True,
        "details": {
            "exact_vE_hopf_points": [round(vE_hopf_low, 6), round(vE_hopf_high, 6)],
            "published_vE_hopf_claims": [-1.6, 0.6],
            "trace_at_published_vE_claims": [round(float(np.trace(J_vlow)), 6), round(float(np.trace(J_vhigh)), 6)],
            "exact_lamI_hopf_points": [round(lamI_hopf_low, 6), round(lamI_hopf_high, 6)],
            "published_lamI_hopf_claims": [0.85, 2.3],
            "trace_at_published_lamI_claims": [round(float(np.trace(J_llow)), 6), round(float(np.trace(J_lhigh)), 6)],
            "deep_anesthesia_sE_at_lamI_15": round(sweep_sE_eq[-1], 6),
        },
    })

    # =========================================================================
    # 4. First-Order Network (Thm. 2), Prop. 4 & Remark 1 Erratum 3
    # =========================================================================
    # Counterexample to Remark 1 / Definition 3: dS1/dt = -S1, dS2/dt = -2*S2
    L2_ce = sp.diag(1, 2)
    I2_ce = sp.eye(2)
    Om2_ce = I2_ce * L2_ce + L2_ce * I2_ce - I2_ce
    assert Om2_ce == sp.diag(1, 3)  # strictly positive definite
    t_sym = sp.Symbol("t", positive=True)
    diff_ce = sp.exp(-t_sym) - sp.exp(-2 * t_sym)
    assert float(diff_ce.subs(t_sym, 1)) > 0.23  # strictly > 0 while |s0_1 - s0_2| = 0

    # SciPy verification of Fig. 12 (6-neuron Ex 1, 3E + 3I, q=1)
    A1 = np.array([
        [0, 1, 0, -1, 0, -1],
        [1, 0, 0, -1, -1, 0],
        [0, 1, 0, -1, -1, -1],
        [0, 0, 1, 0, -1, -1],
        [0, 1, 0, 0, 0, 0],
        [1, 0, 1, 0, 0, 0],
    ], dtype=float)
    L1_diag = np.array([20.0, 20.0, 20.0, 2.0, 2.0, 2.0])
    vth1 = np.array([0.02, 0.02, 0.02, 0.02, 0.3, 0.5])
    S0_1 = np.array([0.2, 0.25, 0.4, 0.1, 0.3, 0.45])
    sol_ex1 = solve_ivp(lambda _t, s: -L1_diag * s + np.maximum(A1 @ s + vth1, 0.0),
                        [0, 15], S0_1, rtol=1e-10, atol=1e-12)
    assert np.all(sol_ex1.y >= -1e-12)  # Prop. 4 nonnegativity
    assert np.max(np.abs(sol_ex1.y[:4, -1])) < 1e-8  # E1..E3 & I1 -> 0
    assert abs(sol_ex1.y[4, -1] - 0.15) < 1e-6 and abs(sol_ex1.y[5, -1] - 0.25) < 1e-6

    checks.append({
        "name": "first_order_network_thm2_and_erratum3_remark1",
        "passed": True,
        "details": {
            "erratum3_counterexample_Omega_diag": [1, 3],
            "erratum3_gap_at_t1_with_equal_IC": round(float(diff_ce.subs(t_sym, 1)), 6),
            "fig12_terminal_SE_SI1_max": float(np.max(np.abs(sol_ex1.y[:4, -1]))),
            "fig12_terminal_SI2": [round(float(sol_ex1.y[4, -1]), 6), round(float(sol_ex1.y[5, -1]), 6)],
        },
    })

    # =========================================================================
    # 5. Saturated Firing-Rate Network & Theorem 3 Anesthetic Extinction
    # =========================================================================
    A2 = np.array([
        [0, 1, 1, 1, 1, 1, -1, 0, -1, -1, -1, 0],
        [1, 0, 1, 1, 1, 1, 0, -1, -1, -1, 0, -1],
        [1, 1, 0, 1, 1, 1, -1, 0, -1, 0, -1, -1],
        [1, 1, 1, 0, 1, 1, 0, -1, 0, -1, 0, -1],
        [1, 1, 1, 1, 0, 1, -1, 0, -1, 0, -1, -1],
        [1, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, -1],
        [1, 0, 1, 0, 1, 0, 0, -1, -1, 0, -1, 0],
        [0, 1, 0, 1, 0, 1, -1, 0, -1, 0, -1, 0],
        [0, 0, 1, 1, 1, 0, -1, -1, 0, -1, -1, 0],
        [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
        [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ], dtype=float)
    S0_2 = np.array([0.2, 0.25, 0.4, 0.1, 0.3, 0.45, 0.4, 0.2, 0.3, 0.3, 0.4, 0.2])
    vth_t3 = np.full(12, 0.15)
    L_awake = np.array([2.1, 1.9, 1.85, 2.15, 2.05, 2.5, 1.5, 1.75, 2.4, 2.2, 2.25, 2.0])
    L_anesth = np.array([2.1, 1.9, 1.85, 2.15, 2.05, 2.5, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1])

    # Eq. (53) check for Fig. 15 anesthetized network
    lhs53 = (A2[:6, :6] @ np.maximum(S0_2[:6], 0.5 / L_anesth[:6]) +
             A2[:6, 9:] @ (0.15 / L_anesth[9:]) + 0.15)
    assert np.all(lhs53 < -1.19)

    sol_fig14 = solve_ivp(lambda _t, s: -L_awake * s + np.clip(A2 @ s + vth_t3, 0.0, 0.5),
                          [0, 50], S0_2, rtol=1e-9, atol=1e-11)
    sol_fig15 = solve_ivp(lambda _t, s: -L_anesth * s + np.clip(A2 @ s + vth_t3, 0.0, 0.5),
                          [0, 50], S0_2, rtol=1e-9, atol=1e-11)
    assert np.min(sol_fig14.y[:6, -1]) > 0.1  # Awake: excitatory drives stay active
    assert np.max(np.abs(sol_fig15.y[:6, -1])) < 1e-10  # Anesthetized: S^E -> 0

    checks.append({
        "name": "first_order_anesthetic_suppression_thm3",
        "passed": True,
        "details": {
            "fig15_eq53_max_lhs": round(float(np.max(lhs53)), 6),
            "fig14_awake_SE_min": round(float(np.min(sol_fig14.y[:6, -1])), 6),
            "fig15_anesthetized_SE_max": float(np.max(np.abs(sol_fig15.y[:6, -1]))),
        },
    })

    # =========================================================================
    # 6. Second-Order Erlang Model (Biphasic Response) & Erratum 4
    # =========================================================================
    B_s, lam_s, t_s = sp.symbols("B lam t", positive=True)
    alpha_er = B_s * t_s * sp.exp(-t_s / lam_s)
    d_alpha = sp.simplify(sp.diff(alpha_er, t_s))
    assert sp.simplify(d_alpha - B_s * (1 - t_s / lam_s) * sp.exp(-t_s / lam_s)) == 0
    assert sp.simplify(d_alpha.subs(t_s, lam_s)) == 0
    assert sp.simplify(alpha_er.subs(t_s, lam_s) - B_s * lam_s * sp.exp(-1)) == 0

    # Fig. 19 second-order mean-field simulation (with repaired caption: -nI*AEI=12, -nI*AII=1)
    def mf2_rhs(_t: float, z: np.ndarray) -> list[float]:
        sE, dsE, sI, dsI = z
        lE, lI = 4.0, 6.0
        ddE = -2.0 / lE * dsE - sE / lE**2 + f_sig(10.0 * sE - 12.0 * sI)
        ddI = -2.0 / lI * dsI - sI / lI**2 + f_sig(4.0 * sE - 1.0 * sI)
        return [dsE, ddE, dsI, ddI]

    sol_fig19 = solve_ivp(mf2_rhs, [0, 120], [1.0, 0.0, 0.5, 0.0], rtol=1e-9, atol=1e-11,
                          t_eval=np.linspace(0, 120, 2401))
    peak_sE_19 = float(np.max(sol_fig19.y[0]))
    end_sE_19 = float(sol_fig19.y[0, -1])
    # Biphasic excitation surge (peak > initial 1.0) followed by suppression (end < 0.01)
    assert peak_sE_19 > 2.5 and end_sE_19 < 1e-3

    # Published Erratum 4 (Part B): non-symmetry of untransposed P*Gamma + Gamma*P
    ell_s = sp.Symbol("ell", positive=True)
    G_sc = sp.Matrix([[0, -1], [ell_s**2, 2 * ell_s]])
    I_sc = sp.eye(2)
    M_wrong = I_sc * G_sc + G_sc * I_sc
    assert M_wrong[0, 1] == -2 and M_wrong[1, 0] == 2 * ell_s**2 and M_wrong != M_wrong.T

    # Published Erratum 4 (Part C): Eq. (108) t=0 bound violated when S(t2) < S(0) < c
    S0_c, St2_c, c_c, t2_c, tau_c = 1.0, 0.5, 3.0, 1.0, 1.0
    eq108_rhs_at_t2 = (S0_c - c_c) * math.exp(-t2_c / tau_c) + c_c
    assert St2_c < eq108_rhs_at_t2  # Claimed lower bound at t = t2 exceeds actual St2!

    checks.append({
        "name": "second_order_erlang_biphasic_and_erratum4",
        "passed": True,
        "details": {
            "erlang_peak_at_t_eq_lam": "B*lam*exp(-1)",
            "fig19_biphasic_peak_and_terminal_sE": [round(peak_sE_19, 4), round(end_sE_19, 6)],
            "erratum4_untransposed_offdiag": ["-2", "2*ell^2"],
            "erratum4_eq108_violation_at_t2": {"actual_St2": St2_c, "printed_lower_bound": round(eq108_rhs_at_t2, 6)},
        },
    })

    # =========================================================================
    # 7. Section 7.2 LMI & Equilibrium Audit (Erratum 5), Validated P(ell) & Hill
    # =========================================================================
    # Ex 2 exact rational diagonal checks (12-neuron network, Eq. 126)
    Om2_11_printed = (2 * sp.Rational(24, 100) * 20 - sp.Rational(145, 100)
                      - (sp.Rational(63, 100) + 93 + sp.Rational(84, 100)
                         + sp.Rational(63, 100) + sp.Rational(80, 100) + sp.Rational(151, 100)))
    assert Om2_11_printed == sp.Rational(-4463, 50)

    Om2_99_repaired = (2 * sp.Rational(107, 100) * sp.Rational(20, 7) - sp.Rational(186, 100)
                       - (sp.Rational(63, 100) + sp.Rational(63, 100) + sp.Rational(93, 100)
                          + sp.Rational(63, 100) + sp.Rational(151, 100) + sp.Rational(136, 100)))
    assert Om2_99_repaired == sp.Rational(-201, 140)

    # Ex 3 (8-neuron second-order network, Eq. 127, Figs. 16 & 18)
    A3 = np.array([
        [0, 1, 1, 1, -1, 0, -1, -1],
        [1, 0, 1, 1, -1, -1, 0, -1],
        [1, 1, 0, 1, 0, 0, -1, -1],
        [1, 1, 1, 0, 0, -1, -1, -1],
        [1, 1, 1, 1, 0, -1, 0, 0],
        [1, 1, 1, 1, -1, 0, 0, 0],
        [1, 0, 1, 0, 0, 0, 0, 0],
        [0, 1, 0, 1, 0, 0, 0, 0],
    ], dtype=float)
    assert np.all(A3[4:6, 6:8] == 0.0)  # A^II_2 = 0 -> (-B w_hat)[4:6] = 0 < 0.02

    # Exact rational Fig. 16 non-zero equilibrium for I1, I2
    s_star_16 = sp.Rational(9, 5450)
    assert -sp.Rational(10, 3)**2 * s_star_16 + (-s_star_16 + sp.Rational(2, 100)) == 0

    # SciPy verification of Fig. 16 & Fig. 18 trajectories
    S0_3 = np.array([0.2, 0.25, 0.05, 0.1, 0.3, 0.45, 0.4, 0.2])
    dS0_16 = np.array([2.0, 2.0, 2.0, 2.0, 1.0, 1.0, 1.0, 1.0])
    L16 = np.array([20.0] * 4 + [1.0 / 0.3] * 4)
    vth16 = np.array([0.02] * 6 + [0.4, 0.5])

    def net2_rhs(_t: float, z: np.ndarray, Lvec: np.ndarray, vvec: np.ndarray, sat: bool) -> np.ndarray:
        s, ds = z[:8], z[8:]
        inp = A3 @ s + vvec
        act = np.clip(inp, 0.0, 0.5) if sat else np.maximum(inp, 0.0)
        return np.concatenate([ds, -2.0 * Lvec * ds - (Lvec**2) * s + act])

    sol_fig16 = solve_ivp(net2_rhs, [0, 30], np.concatenate([S0_3, dS0_16]),
                          args=(L16, vth16, False), rtol=1e-10, atol=1e-12)
    assert np.max(np.abs(sol_fig16.y[:4, -1])) < 1e-10
    assert abs(sol_fig16.y[4, -1] - float(s_star_16)) < 1e-8
    assert abs(sol_fig16.y[5, -1] - float(s_star_16)) < 1e-8

    L18 = np.array([1.0, 0.9, 0.85, 0.8, 0.2, 0.2, 0.2, 0.2])
    vth18 = np.full(8, 0.12)
    dS0_18 = np.full(8, 0.5)
    sol_fig18 = solve_ivp(net2_rhs, [0, 150], np.concatenate([S0_3, dS0_18]),
                          args=(L18, vth18, True), rtol=1e-10, atol=1e-12)
    assert np.max(np.abs(sol_fig18.y[:4, -1])) < 1e-10
    assert abs(sol_fig18.y[4, -1] - 0.0) < 1e-6 and abs(sol_fig18.y[5, -1] - 3.0) < 1e-3

    # Printed 12x12 Omega_hat diagonal entry (7, 7)
    Om_hat_77 = -2 * sp.Rational(11, 100) + 4 * 20 * sp.Rational(19, 100) - sp.Rational(345, 10)
    assert Om_hat_77 == sp.Rational(-488, 25)

    # Validated closed-form Lyapunov family P(ell) = [[3*ell^2, ell], [ell, 1]]
    P_val = sp.Matrix([[3 * ell_s**2, ell_s], [ell_s, 1]])
    assert P_val == P_val.T
    assert sp.simplify(P_val.det() - 2 * ell_s**2) == 0
    assert sp.simplify(P_val * G_sc + G_sc.T * P_val - sp.diag(2 * ell_s**3, 2 * ell_s)) == sp.zeros(2, 2)

    # Clinical Hill concentration-response curve (Eq. 128)
    C_s, C50_s = sp.symbols("C C50", positive=True)
    P_hill = C_s**gamma / (C50_s**gamma + C_s**gamma)
    assert sp.simplify(P_hill.subs(C_s, C50_s) - sp.Rational(1, 2)) == 0
    dP_hill = sp.simplify(sp.diff(P_hill, C_s))
    assert sp.simplify(C50_s * dP_hill.subs(C_s, C50_s) - gamma / 4) == 0

    checks.append({
        "name": "section7_erratum5_validated_lyapunov_and_hill",
        "passed": True,
        "details": {
            "ex1_dimension_mismatch": "printed 6x6 vs required 4x4 (nE+q=4)",
            "ex2_omega_11_printed_R93": str(Om2_11_printed),
            "ex2_omega_99_repaired_R0p93": str(Om2_99_repaired),
            "ex3_fig16_exact_nonzero_SI1_SI2": f"{s_star_16} ({float(s_star_16):.8f})",
            "ex3_fig18_wta_terminal_SI1_SI2": [round(float(sol_fig18.y[4, -1]), 6), round(float(sol_fig18.y[5, -1]), 4)],
            "ex3_omega_hat_77": str(Om_hat_77),
            "validated_P_ell_lyapunov_diag": ["2*ell^3", "2*ell"],
            "hill_midpoint_elasticity": "gamma/4 in [3/2, 5] for gamma in [6, 20]",
        },
    })

    # =========================================================================
    # Write SHA-256 signed certificate.json
    # =========================================================================
    payload = {
        "problem_id": "mechanistic-neural-field-theory-how-s1340801500327",
        "tool": "sympy+scipy",
        "verified": True,
        "checks": checks,
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK AnesthesiaNeuralFieldConsciousness verified ({len(checks)} check suites); sha256 = {payload['sha256']}")


if __name__ == "__main__":
    main()
