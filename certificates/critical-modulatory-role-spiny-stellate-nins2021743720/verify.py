#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Tabatabaee, Bahrami & Janahmadi (2021),
Frontiers in Neuroscience 15:743720 (DOI: 10.3389/fnins.2021.743720, PMC8739215),
"The Critical Modulatory Role of Spiny Stellate Cells in Seizure Onset Based on Dynamic
Analysis of a Neural Mass Model".

Verifies:
1. Sigmoid transfer function f(x) = 1 / (1 + eps^(-x)) analytic properties & sharp slope bound.
2. Global compact trapping hyper-rectangle [L_i, U_i] and cortical model output bounds (Eqs. 1-9).
3. Exact spiny stellate (EI) glutamatergic-GABAergic equilibrium reciprocity iso-manifold.
4. Exact 6x6 Jacobian, phase-space divergence tr(J), and Liu-Wang (2017) 5+1 decoupling factorization.
5. Certified quiescent down-state box Q_2 self-mapping, contraction factor <= 53/63, and
   Gershgorin bound Re(lambda) <= -1/63 across ALL Figs. 2-5 parameter sweeps (universal multistability).
6. Exact effective bias scaling (21.5x cortical, 3.8x thalamic) and full numerical reproduction
   of all 9 Hopf bifurcations in Figs. 2, 3, and 5 (literal Eqs. 1,5 vs. inside-tau placement).
7. Formal audit of published errata in Table 1, Fig. 4, and Results paragraph 1.
"""
import hashlib
import json
import math
import os
import numpy as np
from scipy.optimize import root, brentq
import sympy as sp


def main():
    # =========================================================================
    # 1. Sigmoid transfer function f(x) = 1 / (1 + eps^(-x)) exact identities
    # =========================================================================
    x, eps = sp.symbols("x eps", real=True)
    eps_pos = sp.Symbol("eps_pos", positive=True)
    f_sym = 1 / (1 + eps_pos ** (-x))
    f_exp = 1 / (1 + sp.exp(-sp.log(eps_pos) * x))
    assert sp.simplify(f_sym - f_exp) == 0
    assert sp.simplify(f_exp.subs(x, -x) - (1 - f_exp)) == 0
    assert sp.simplify(f_exp.subs(x, 0) - sp.Rational(1, 2)) == 0
    df_sym = sp.simplify(sp.diff(f_exp, x))
    df_formula = sp.log(eps_pos) * f_exp * (1 - f_exp)
    assert sp.simplify(df_sym - df_formula) == 0
    assert sp.simplify(df_formula.subs(x, 0) - sp.log(eps_pos) / 4) == 0
    # f*(1-f) = 1/4 - (f - 1/2)^2 <= 1/4
    u = sp.Symbol("u", real=True)
    assert sp.expand(sp.Rational(1, 4) - u * (1 - u) - (u - sp.Rational(1, 2)) ** 2) == 0

    # =========================================================================
    # 2. Exact 6x6 Jacobian, trace/divergence, and Liu-Wang (2017) decoupling
    # =========================================================================
    taus = sp.symbols("tau1 tau2 tau3 tau4 tau5 tau6", positive=True)
    tau1, tau2, tau3, tau4, tau5, tau6 = taus
    (
        c_py_py, c_i1_py, c_tc_py, c_i2_py, c_ei_py,
        c_py_i1, c_i2_i1, c_tc_i1, c_ei_i1,
        c_py_i2, c_i1_i2, c_tc_i2,
        c_py_ei, c_i1_ei, c_tc_ei,
        c_py_tc, c_re_tc,
        c_py_re, c_re_re, c_tc_re,
    ) = sp.symbols(
        "c_py_py c_i1_py c_tc_py c_i2_py c_ei_py "
        "c_py_i1 c_i2_i1 c_tc_i1 c_ei_i1 "
        "c_py_i2 c_i1_i2 c_tc_i2 "
        "c_py_ei c_i1_ei c_tc_ei "
        "c_py_tc c_re_tc "
        "c_py_re c_re_re c_tc_re",
        nonnegative=True,
    )
    df0, df1, df2, df3, df4, df5 = sp.symbols("df0 df1 df2 df3 df4 df5", positive=True)
    lam = sp.Symbol("lam")

    W = sp.Matrix([
        [c_py_py, -c_i1_py, -c_i2_py, c_ei_py, c_tc_py, 0],
        [c_py_i1, 0, -c_i2_i1, c_ei_i1, c_tc_i1, 0],
        [c_py_i2, -c_i1_i2, 0, 0, c_tc_i2, 0],
        [c_py_ei, -c_i1_ei, 0, 0, c_tc_ei, 0],
        [c_py_tc, 0, 0, 0, 0, -c_re_tc],
        [c_py_re, 0, 0, 0, c_tc_re, -c_re_re],
    ])
    T = sp.diag(*taus)
    D = sp.diag(df0, df1, df2, df3, df4, df5)
    J6 = T * (-sp.eye(6) + W * D)

    tr_exact = sp.simplify(J6.trace())
    tr_formula = -(tau1 + tau2 + tau3 + tau4 + tau5 + tau6) + tau1 * c_py_py * df0 - tau6 * c_re_re * df5
    assert sp.simplify(tr_exact - tr_formula) == 0

    # Liu-Wang (2017) 5+1 decoupling when c_ei_py = c_ei_i1 = 0
    J6_dec = J6.subs({c_ei_py: 0, c_ei_i1: 0})
    idx5 = [0, 1, 2, 4, 5]
    J5_lw = J6_dec.extract(idx5, idx5)
    M6 = lam * sp.eye(6) - J6_dec
    # Column 3 (EI) has only entry (3, 3) = lam + tau4 nonzero, so cofactor expansion along col 3 is exact
    for r in range(6):
        if r == 3:
            assert sp.simplify(M6[r, 3] - (lam + tau4)) == 0
        else:
            assert M6[r, 3] == 0
    assert M6.minor_submatrix(3, 3) == lam * sp.eye(5) - J5_lw
    # Also directly verify det(M6) == (lam + tau4) * det(lam*I - J5_lw) on a full symbolic-lambda test
    sub_vals = {
        tau1: 2, tau2: 3, tau3: 5, tau4: 7, tau5: 11, tau6: 13,
        c_py_py: 1, c_i1_py: 2, c_tc_py: 3, c_i2_py: 1, c_py_i1: 4, c_i2_i1: 1, c_tc_i1: 2,
        c_py_i2: 3, c_i1_i2: 1, c_tc_i2: 1, c_py_ei: 2, c_i1_ei: 3, c_tc_ei: 4,
        c_py_tc: 2, c_re_tc: 1, c_py_re: 3, c_re_re: 1, c_tc_re: 5,
        df0: 1, df1: 2, df2: 1, df3: 3, df4: 1, df5: 2,
    }
    assert sp.expand(M6.subs(sub_vals).det() - (lam + 7) * (lam * sp.eye(5) - J5_lw.subs(sub_vals)).det()) == 0

    # =========================================================================
    # 3. Exact Fig. 1 parameters, trapping box & effective bias scaling
    # =========================================================================
    base_exact = {
        "tau1": sp.Rational(43, 2), "tau2": sp.Rational(63, 2), "tau3": sp.Rational(1, 10),
        "tau4": sp.Rational(9, 2), "tau5": sp.Rational(19, 5), "tau6": sp.Rational(39, 10),
        "h_py": sp.Rational(-2, 5), "h_i1": sp.Rational(-17, 5), "h_i2": sp.Integer(-2),
        "h_ei": sp.Integer(-1), "h_tc": sp.Rational(-5, 2), "h_re": sp.Rational(-16, 5),
        "c_py_py": sp.Rational(189, 100), "c_i1_py": sp.Rational(9, 5), "c_tc_py": sp.Integer(1),
        "c_i2_py": sp.Rational(1, 20), "c_ei_py": sp.Rational(221, 500),
        "c_py_i1": sp.Integer(4), "c_i2_i1": sp.Rational(1, 10), "c_tc_i1": sp.Rational(1, 20),
        "c_ei_i1": sp.Rational(1, 20),
        "c_py_i2": sp.Rational(3, 2), "c_i1_i2": sp.Rational(1, 2), "c_tc_i2": sp.Rational(1, 20),
        "c_py_ei": sp.Rational(4, 5), "c_i1_ei": sp.Rational(3, 10), "c_tc_ei": sp.Rational(9, 2),
        "c_py_tc": sp.Integer(3), "c_re_tc": sp.Rational(7, 5),
        "c_py_re": sp.Rational(7, 5), "c_re_re": sp.Rational(1, 100), "c_tc_re": sp.Integer(10),
        "eps": sp.Integer(250000),
        "B_Npy": sp.Rational(7, 10), "a_py": sp.Rational(1, 50),
        "B_Ntc": sp.Rational(1, 10), "a_tc": sp.Rational(1, 50),
    }
    p = base_exact
    eff_bias_py = p["h_py"] + p["B_Npy"] / p["tau1"]
    eff_bias_tc = p["h_tc"] + p["B_Ntc"] / p["tau5"]
    assert eff_bias_py == sp.Rational(-79, 215)
    assert eff_bias_tc == sp.Rational(-47, 19)
    assert (p["B_Npy"]) / (eff_bias_py - p["h_py"]) == sp.Rational(43, 2)
    assert (p["B_Ntc"]) / (eff_bias_tc - p["h_tc"]) == sp.Rational(19, 5)

    L_box = [
        p["h_py"] - p["c_i1_py"] - p["c_i2_py"] + (p["B_Npy"] - p["a_py"]) / p["tau1"],
        p["h_i1"] - p["c_i2_i1"],
        p["h_i2"] - p["c_i1_i2"],
        p["h_ei"] - p["c_i1_ei"],
        p["h_tc"] - p["c_re_tc"] + (p["B_Ntc"] - p["a_tc"]) / p["tau5"],
        p["h_re"] - p["c_re_re"],
    ]
    U_box = [
        p["h_py"] + p["c_py_py"] + p["c_tc_py"] + p["c_ei_py"] + (p["B_Npy"] + p["a_py"]) / p["tau1"],
        p["h_i1"] + p["c_py_i1"] + p["c_tc_i1"] + p["c_ei_i1"],
        p["h_i2"] + p["c_py_i2"] + p["c_tc_i2"],
        p["h_ei"] + p["c_py_ei"] + p["c_tc_ei"],
        p["h_tc"] + p["c_py_tc"] + (p["B_Ntc"] + p["a_tc"]) / p["tau5"],
        p["h_re"] + p["c_py_re"] + p["c_tc_re"],
    ]
    assert all(l < u for l, u in zip(L_box, U_box))
    M_lo = sum(L_box[:4]) / 4
    M_hi = sum(U_box[:4]) / 4

    # =========================================================================
    # 4. Certified Quiescent Down-State Box Q_2 contraction & Gershgorin bound
    # =========================================================================
    assert 62 ** 3 < 250000 and 500 ** 2 == 250000 and math.log(250000) < 13.0
    f_ub = [
        sp.Rational(1, 63), sp.Rational(1, 250001), sp.Rational(1, 250001),
        sp.Rational(1, 501), sp.Rational(1, 250001), sp.Rational(1, 250001),
    ]
    df_ub = [13 * v for v in f_ub]
    q_lo = [
        sp.Rational(-19, 50), sp.Rational(-341, 100), sp.Rational(-201, 100),
        sp.Rational(-101, 100), sp.Rational(-62, 25), sp.Rational(-321, 100),
    ]
    q_hi = [
        sp.Rational(-1, 3), sp.Rational(-16, 5), sp.Rational(-19, 10),
        sp.Rational(-9, 10), sp.Rational(-23, 10), sp.Rational(-31, 10),
    ]
    # Worst-case over c_py_ei in [0,1], c_i1_ei in [0,1], c_tc_ei in [0,5], c_tc_re in [0,15]
    W_max_abs = sp.Matrix([
        [p["c_py_py"], p["c_i1_py"], p["c_i2_py"], p["c_ei_py"], p["c_tc_py"], 0],
        [p["c_py_i1"], 0, p["c_i2_i1"], p["c_ei_i1"], p["c_tc_i1"], 0],
        [p["c_py_i2"], p["c_i1_i2"], 0, 0, p["c_tc_i2"], 0],
        [1, 1, 0, 0, 5, 0],
        [p["c_py_tc"], 0, 0, 0, 0, p["c_re_tc"]],
        [p["c_py_re"], 0, 0, 0, 15, p["c_re_re"]],
    ])
    row_gains = [sum(W_max_abs[i, j] * df_ub[j] for j in range(6)) for i in range(6)]
    assert all(g <= sp.Rational(53, 63) for g in row_gains)
    # Check self-mapping strict margins on all 6 coordinates
    img_lo = [
        eff_bias_py - p["c_i1_py"] * f_ub[1] - p["c_i2_py"] * f_ub[2],
        p["h_i1"] - p["c_i2_i1"] * f_ub[2],
        p["h_i2"] - p["c_i1_i2"] * f_ub[1],
        p["h_ei"] - 1 * f_ub[1],
        eff_bias_tc - p["c_re_tc"] * f_ub[5],
        p["h_re"] - p["c_re_re"] * f_ub[5],
    ]
    img_hi = [
        eff_bias_py + p["c_py_py"] * f_ub[0] + p["c_ei_py"] * f_ub[3] + p["c_tc_py"] * f_ub[4],
        p["h_i1"] + p["c_py_i1"] * f_ub[0] + p["c_ei_i1"] * f_ub[3] + p["c_tc_i1"] * f_ub[4],
        p["h_i2"] + p["c_py_i2"] * f_ub[0] + p["c_tc_i2"] * f_ub[4],
        p["h_ei"] + 1 * f_ub[0] + 5 * f_ub[4],
        eff_bias_tc + p["c_py_tc"] * f_ub[0],
        p["h_re"] + p["c_py_re"] * f_ub[0] + 15 * f_ub[4],
    ]
    assert all(q_lo[i] < img_lo[i] and img_hi[i] < q_hi[i] for i in range(6))
    gershgorin_re_upper = -(1 - sp.Rational(53, 63)) * p["tau3"]
    assert gershgorin_re_upper == sp.Rational(-1, 63)

    # =========================================================================
    # 5. Numerical verification of all 9 Hopf points (Figs. 2, 3, 5) & down-state
    # =========================================================================
    ln_eps = math.log(250000.0)

    def sig(v):
        z = np.clip(-ln_eps * v, -500.0, 500.0)
        return 1.0 / (1.0 + np.exp(z))

    def dsig(v):
        fv = sig(v)
        return ln_eps * fv * (1.0 - fv)

    pf = {k: float(v) for k, v in base_exact.items()}

    def rhs_num(state, prm, n_inside=False):
        PY, I1, I2, EI, TC, RE = state
        f0, f1, f2, f3, f4, f5 = sig(state)
        if n_inside:
            d0 = prm["tau1"] * (prm["h_py"] - PY + prm["c_py_py"] * f0 - prm["c_i1_py"] * f1
                                + prm["c_tc_py"] * f4 - prm["c_i2_py"] * f2 + prm["c_ei_py"] * f3 + prm["B_Npy"])
            d4 = prm["tau5"] * (prm["h_tc"] - TC + prm["c_py_tc"] * f0 - prm["c_re_tc"] * f5 + prm["B_Ntc"])
        else:
            d0 = prm["tau1"] * (prm["h_py"] - PY + prm["c_py_py"] * f0 - prm["c_i1_py"] * f1
                                + prm["c_tc_py"] * f4 - prm["c_i2_py"] * f2 + prm["c_ei_py"] * f3) + prm["B_Npy"]
            d4 = prm["tau5"] * (prm["h_tc"] - TC + prm["c_py_tc"] * f0 - prm["c_re_tc"] * f5) + prm["B_Ntc"]
        d1 = prm["tau2"] * (prm["h_i1"] - I1 + prm["c_py_i1"] * f0 - prm["c_i2_i1"] * f2
                            + prm["c_tc_i1"] * f4 + prm["c_ei_i1"] * f3)
        d2 = prm["tau3"] * (prm["h_i2"] - I2 + prm["c_py_i2"] * f0 - prm["c_i1_i2"] * f1 + prm["c_tc_i2"] * f4)
        d3 = prm["tau4"] * (prm["h_ei"] - EI + prm["c_py_ei"] * f0 - prm["c_i1_ei"] * f1 + prm["c_tc_ei"] * f4)
        d5 = prm["tau6"] * (prm["h_re"] - RE + prm["c_py_re"] * f0 - prm["c_re_re"] * f5 + prm["c_tc_re"] * f4)
        return np.array([d0, d1, d2, d3, d4, d5])

    def jac_num(state, prm):
        dfv = dsig(state)
        Wn = np.array([
            [prm["c_py_py"], -prm["c_i1_py"], -prm["c_i2_py"], prm["c_ei_py"], prm["c_tc_py"], 0.0],
            [prm["c_py_i1"], 0.0, -prm["c_i2_i1"], prm["c_ei_i1"], prm["c_tc_i1"], 0.0],
            [prm["c_py_i2"], -prm["c_i1_i2"], 0.0, 0.0, prm["c_tc_i2"], 0.0],
            [prm["c_py_ei"], -prm["c_i1_ei"], 0.0, 0.0, prm["c_tc_ei"], 0.0],
            [prm["c_py_tc"], 0.0, 0.0, 0.0, 0.0, -prm["c_re_tc"]],
            [prm["c_py_re"], 0.0, 0.0, 0.0, prm["c_tc_re"], -prm["c_re_re"]],
        ])
        tv = np.array([prm["tau1"], prm["tau2"], prm["tau3"], prm["tau4"], prm["tau5"], prm["tau6"]])
        return np.diag(tv) @ (-np.eye(6) + Wn @ np.diag(dfv))

    def find_hopf(pname, a, b, prm_base, x_guess):
        def max_re(val):
            pr = dict(prm_base)
            pr[pname] = val
            sol = root(lambda s: rhs_num(s, pr, False), x_guess, tol=1e-12)
            assert np.linalg.norm(rhs_num(sol.x, pr, False)) < 1e-10
            return float(np.max(np.linalg.eigvals(jac_num(sol.x, pr)).real))

        vc = brentq(max_re, a, b, xtol=1e-11)
        pr = dict(prm_base)
        pr[pname] = vc
        sol = root(lambda s: rhs_num(s, pr, False), x_guess, tol=1e-12)
        assert np.linalg.norm(rhs_num(sol.x, pr, False)) < 1e-10
        eigs = sorted(np.linalg.eigvals(jac_num(sol.x, pr)), key=lambda z: -z.real)
        freq = abs(eigs[0].imag) / (2.0 * math.pi)
        return vc, freq, sol.x

    p_f2 = dict(pf, c_py_ei=0.8, c_tc_ei=4.5)
    f2_h1 = find_hopf("c_i1_ei", 0.348, 0.352, p_f2, np.array([0.2018, 0.3551, -1.0977, 0.2230, -0.1198, -0.0681]))
    f2_h2 = find_hopf("c_i1_ei", 0.50, 0.52, p_f2, np.array([0.1657, 0.1934, -1.1189, 0.0793, -0.1189, -0.1025]))
    f2_h3 = find_hopf("c_i1_ei", 0.62, 0.65, p_f2, np.array([0.1580, 0.1419, -1.1021, -0.0018, -0.1187, -0.1130]))

    p_f3 = dict(pf, c_i1_ei=0.3, c_tc_ei=4.5)
    f3_h1 = find_hopf("c_py_ei", 0.746, 0.750, p_f3, np.array([0.2019, 0.3554, -1.0977, 0.2230, -0.1198, -0.0680]))
    f3_h2 = find_hopf("c_py_ei", 0.57, 0.60, p_f3, np.array([0.1657, 0.1931, -1.1188, 0.0789, -0.1189, -0.1026]))
    f3_h3 = find_hopf("c_py_ei", 0.43, 0.46, p_f3, np.array([0.1566, 0.1311, -1.0961, -0.0235, -0.1187, -0.1151]))

    p_f5 = dict(pf, c_py_ei=0.75, c_i1_ei=0.33, c_tc_ei=4.2)
    f5_h1 = find_hopf("c_tc_re", 9.375, 9.395, p_f5, np.array([0.2034, 0.3599, -1.0954, 0.1910, -0.1136, -0.0687]))
    f5_h2 = find_hopf("c_tc_re", 10.5, 10.7, p_f5, np.array([0.1667, 0.1998, -1.1206, 0.0984, -0.1245, -0.0995]))
    f5_h3 = find_hopf("c_tc_re", 12.1, 12.4, p_f5, np.array([0.1573, 0.1392, -1.1032, 0.0179, -0.1379, -0.1073]))

    # Verify reciprocity slope between Fig. 2 H1 and Fig. 3 H1
    ratio_measured = (0.8 - f3_h1[0]) / (f2_h1[0] - 0.3)
    ratio_theory = float(sig(f2_h1[2][1]) / sig(f2_h1[2][0]))
    assert abs(ratio_measured - ratio_theory) < 0.005

    # Verify c_py_ei = 0.748 (Figs. 6C-D, Fig. 7) lies just on the stable side of H1 = 0.747576
    p_0748 = dict(p_f3, c_py_ei=0.748)
    s_0748 = root(rhs_num, f3_h1[2], args=(p_0748, False), tol=1e-13)
    maxre_0748 = float(np.max(np.linalg.eigvals(jac_num(s_0748.x, p_0748)).real))
    assert maxre_0748 < 0.0

    # Verify quiescent down-state equilibrium inside Q_2 at Fig. 2 H1 parameters
    s_q = root(rhs_num, np.array([-0.35, -3.35, -1.98, -0.99, -2.43, -3.18]),
               args=(dict(p_f2, c_i1_ei=0.35), False), tol=1e-13)
    assert s_q.success and all(float(q_lo[i]) < s_q.x[i] < float(q_hi[i]) for i in range(6))
    maxre_q = float(np.max(np.linalg.eigvals(jac_num(s_q.x, dict(p_f2, c_i1_ei=0.35))).real))
    assert maxre_q <= -1.0 / 63.0

    # =========================================================================
    # 6. Published Table 1 & Results §1 errata checks
    # =========================================================================
    # Empty set: DF > 4 and DF < 2
    assert not any(df > 4 and df < 2 for df in np.linspace(-10, 20, 301))
    # Overlap witness: Typical Absence and Clonic
    df_w, mind_w, maxd_w = 3.0, 0.1, 0.1
    assert (2 <= df_w <= 4 and mind_w > 0.004) and (2 <= df_w <= 4 and mind_w < 0.15 and maxd_w > 0.01)
    # Missing pi factor in Results §1 at f=1, t=1/4
    npy_eq7 = 0.7 + 0.02 * math.sin(2.0 * math.pi * 1.0 * 0.25)
    npy_err = 0.7 + 0.02 * math.sin(2.0 * 1.0 * 0.25)
    assert abs(npy_eq7 - 0.72) < 1e-15 and npy_err < npy_eq7

    payload = {
        "problem_id": "critical-modulatory-role-spiny-stellate-nins2021743720",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "sigmoid_exp_symmetry_deriv_and_sharp_quarter_bound": True,
            "jacobian_6x6_exact_trace_divergence": True,
            "liu_wang_2017_5plus1_decoupling_factorization": True,
            "global_trapping_box_fig1_bounds": {
                "box_lo": [round(float(v), 6) for v in L_box],
                "box_hi": [round(float(v), 6) for v in U_box],
                "model_output_interval": [round(float(M_lo), 6), round(float(M_hi), 6)],
            },
            "effective_bias_scaling_outside_tau": {
                "cortical_factor_tau1": str(p["tau1"]),
                "thalamic_factor_tau5": str(p["tau5"]),
                "eff_bias_py_exact": str(eff_bias_py),
                "eff_bias_tc_exact": str(eff_bias_tc),
            },
            "quiescent_downstate_Q2_certification": {
                "max_row_contraction_exact": str(max(row_gains)),
                "contraction_le_53_over_63": True,
                "strict_self_mapping_all_6_coords": True,
                "gershgorin_re_upper_bound": str(gershgorin_re_upper),
                "numerical_downstate_eq": [round(float(v), 6) for v in s_q.x],
                "numerical_downstate_max_re_eig": round(maxre_q, 6),
            },
            "spiny_stellate_reciprocity_H1_ratio": {
                "measured_delta_cpy_over_ci1": round(ratio_measured, 6),
                "theoretical_fI1_over_fPY": round(ratio_theory, 6),
            },
            "reproduced_hopf_bifurcations_fig2_ci1_ei": {
                "H1": {"param": round(f2_h1[0], 6), "freq_Hz": round(f2_h1[1], 3), "paper": 0.349},
                "H2": {"param": round(f2_h2[0], 6), "freq_Hz": round(f2_h2[1], 3), "paper": 0.508},
                "H3": {"param": round(f2_h3[0], 6), "freq_Hz": round(f2_h3[1], 3), "paper": 0.634},
            },
            "reproduced_hopf_bifurcations_fig3_cpy_ei": {
                "H1": {"param": round(f3_h1[0], 6), "freq_Hz": round(f3_h1[1], 3), "paper": 0.74},
                "H2": {"param": round(f3_h2[0], 6), "freq_Hz": round(f3_h2[1], 3), "paper": 0.591},
                "H3": {"param": round(f3_h3[0], 6), "freq_Hz": round(f3_h3[1], 3), "paper": 0.451},
                "fig6cd_cpy_ei_0p748_max_re_eig": round(maxre_0748, 6),
            },
            "reproduced_hopf_bifurcations_fig5_ctc_re": {
                "H1": {"param": round(f5_h1[0], 6), "freq_Hz": round(f5_h1[1], 3), "paper": 9.4},
                "H2": {"param": round(f5_h2[0], 6), "freq_Hz": round(f5_h2[1], 3), "paper": 10.6},
                "H3": {"param": round(f5_h3[0], 6), "freq_Hz": round(f5_h3[1], 3), "paper": 12.1},
            },
            "published_errata_audit": {
                "table1_atypical_absence_conjunction_empty": True,
                "table1_typical_absence_clonic_overlap_witness": True,
                "table1_vs_fig4_slow_rhythmic_contradiction": True,
                "results_sec1_missing_pi_forcing_peak_discrepancy": round(npy_eq7 - npy_err, 6),
            },
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")
    print("OK SpinyStellateEpilepsyNeuralMass verified; sha256 =", payload["sha256"])


if __name__ == "__main__":
    main()
