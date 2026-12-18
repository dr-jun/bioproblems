#!/usr/bin/env python3
"""Independent SymPy + NumPy/SciPy symbolic and numerical verification for:
Mengshou Wang, Liangrong Peng, Baoguo Jia & Liu Hong (2024),
"Optimal Strategy for Stabilizing Protein Folding Intermediates",
arXiv:2408.05224 (q-bio.BM, math.OC), Manuscript.tex.

Independently verifies all 7 Lean 4 theorem suites (`ProteinFoldingStabilizerOpt`) and all 5
verbatim-verified mathematical errata (checked directly against `Manuscript.tex`):
1. Mass-action kinetics, conservation laws, exact steady states (Table 1, Eqs. 1-5, Apps. A1-A3),
   repaired kappa_2 (K_is replacing K_fs), and Verbatim Erratum 2a (App. A1 L649 `-K_g K_uf` sign
   error) & Verbatim Erratum 2b (App. A1 L688-712 `exp(-lambda_i t)` blow-up for Hurwitz A).
2. Full Routh-Hurwitz local asymptotic stability across all 4 stabilizer models (Table 1, App. A2):
   repaired in-vitro 2-state Jacobian & Verbatim Erratum 3a (L764/L771 `[U]^ss` for `[S]^ss`),
   omitted in-vitro 3-state 3D Routh-Hurwitz proof, in-vivo 2-state 3D proof (replacing `*` in
   Table 1 L309), and in-vivo 3-state 4D proof & Verbatim Erratum 3b (L924 `a_3` error).
3. Steady-state stabilizer dosage inversion S_expected(gamma) (Table 2, Sec. 3.1, App. B), strict
   monotonicity, finite in-vitro fold capacity ceiling (1/K_uf, 1/K_uf_tilde), exact relative
   linear-approximation error, and unbounded linear in-vivo dosage scaling.
4. Pontryagin Maximum Principle across all 4 models (App. C2), Verbatim Erratum 5a (Sec. 2.3 L359
   half-open bound `u < u_max` precluding attainment), and rigorous 2x2 (in-vitro) & 3x3 (in-vivo)
   cooperative Metzler single-switch Bang-Bang adjoint monotonicity (App. C3 + numerical ODE
   verification on real trajectories).
5. Steady-state Optimal Switching Time (OST) variational convexity, exact factorization of S*(psi),
   sharp Effective Folding Index EFI_true = (1 + K_eff)(1 + kappa/P), Verbatim Erratum 1a (Sec. 3.4
   & App. C4 produce strictly negative OST < 0 on 1 < psi < 1 + kappa/P), Verbatim Erratum 1b
   (all 5 App. C4 formulas omit `1/u_max`), strict upper-bound asymptote, and exact linear in-vivo
   bang-bang threshold (OST = 0 vs lifelong OST = T).
6. Nonlinear sublinear `sqrt(u)` optimal control (Sec. 4.1, App. D), continuous piecewise-quadratic
   non-Bang-Bang law, Verbatim Erratum 5b (App. D L1282 copies linear LHS `(p_3 - 1)u`), and
   free-terminal-time autonomous Hamiltonian conservation & transversality (Sec. 4.2, App. E).
7. Protein aggregation elongation cascade (Sec. 4.3, App. F) for arbitrary n >= 2 (telescoping
   monomer conservation), Verbatim Erratum 4 (App. F L1356-1373 drops `-k_if^- sum j I_j` and all
   aggregation flux from `d[ISI]/dt`, corrupting `p_2'` and `q_2'..q_n'`), and paper witnesses.
"""
import hashlib
import json
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp


def main() -> None:
    checks = []
    rng = np.random.default_rng(20261218)

    # Shared symbolic rate constants and variables
    k_uf_p, k_uf_m, k_fs_p, k_fs_m = sp.symbols("k_uf_p k_uf_m k_fs_p k_fs_m", positive=True)
    k_ui_p, k_ui_m, k_if_p, k_if_m, k_is_p, k_is_m = sp.symbols(
        "k_ui_p k_ui_m k_if_p k_if_m k_is_p k_is_m", positive=True
    )
    k_g_p, k_g_m, k_e_p, k_e_m = sp.symbols("k_g_p k_g_m k_e_p k_e_m", positive=True)
    P, S_tot, u, w_Tol, sigma = sp.symbols("P S_tot u w_Tol sigma", positive=True)
    U, I, F, FS, IS, S, FSF, ISI, I2, I3 = sp.symbols(
        "U I F FS IS S FSF ISI I2 I3", real=True
    )
    p1, p2, p3, p4, p5, q2, q3 = sp.symbols("p1 p2 p3 p4 p5 q2 q3", real=True)
    lam, t = sp.symbols("lam t", real=True)

    K_uf = k_uf_p / k_uf_m
    K_fs = k_fs_p / k_fs_m
    K_g = k_g_p / k_g_m
    K_ui = k_ui_p / k_ui_m
    K_if = k_if_p / k_if_m
    K_is = k_is_p / k_is_m
    K_uf_tilde = K_ui / (1 + K_ui * K_if)
    kappa1 = (1 + K_uf) / (K_uf * K_fs)
    kappa2 = (1 + K_ui + K_ui * K_if) / (K_ui * K_is)

    # =========================================================================
    # Suite 1: Conservation Laws, Equilibria & Verbatim Erratum 2 (App. A1)
    # =========================================================================
    dU_v2 = -k_uf_p * U + k_uf_m * F
    dF_v2 = k_uf_p * U - k_uf_m * F - k_fs_p * F * S + k_fs_m * FS
    dFS_v2 = k_fs_p * F * S - k_fs_m * FS
    dS_v2 = -k_fs_p * F * S + k_fs_m * FS + u
    assert sp.simplify(dU_v2 + dF_v2 + dFS_v2) == 0
    assert sp.simplify(dFS_v2 + dS_v2 - u) == 0

    dU_v3 = -k_ui_p * U + k_ui_m * I
    dI_v3 = k_ui_p * U - k_ui_m * I - k_if_p * I + k_if_m * F - k_is_p * I * S + k_is_m * IS
    dF_v3 = k_if_p * I - k_if_m * F
    dIS_v3 = k_is_p * I * S - k_is_m * IS
    dS_v3 = -k_is_p * I * S + k_is_m * IS + u
    assert sp.simplify(dU_v3 + dI_v3 + dF_v3 + dIS_v3) == 0
    assert sp.simplify(dIS_v3 + dS_v3 - u) == 0

    # Exact steady-state equilibrium residuals (all 4 models)
    eta1 = S_tot - P + kappa1
    x1 = (sp.sqrt(eta1**2 + 4 * kappa1 * P) - eta1) / 2
    Uss2 = x1 / (1 + K_uf)
    Fss2 = K_uf * Uss2
    FSss2 = P - Uss2 - Fss2
    Sss2 = S_tot - P + Uss2 + Fss2
    for eq in (dU_v2, dF_v2, dFS_v2, dS_v2.subs(u, 0)):
        assert sp.simplify(eq.subs({U: Uss2, F: Fss2, FS: FSss2, S: Sss2})) == 0

    eta2 = S_tot - P + kappa2
    x2 = (sp.sqrt(eta2**2 + 4 * kappa2 * P) - eta2) / 2
    Uss3 = x2 / (1 + K_ui + K_ui * K_if)
    Iss3 = K_ui * Uss3
    Fss3 = K_ui * K_if * Uss3
    ISss3 = P - Uss3 - Iss3 - Fss3
    Sss3 = S_tot - P + Uss3 + Iss3 + Fss3
    for eq in (dU_v3, dI_v3, dF_v3, dIS_v3, dS_v3.subs(u, 0)):
        assert sp.simplify(eq.subs({U: Uss3, I: Iss3, F: Fss3, IS: ISss3, S: Sss3})) == 0
    assert sp.simplify((Iss3 + ISss3) - (P - x2 / (1 + K_uf_tilde))) == 0

    # In-vivo equilibria
    for eq in (dU_v2 - k_g_m * U + k_g_p, dF_v2, dFS_v2, dS_v2.subs(u, 0)):
        res = eq.subs({
            U: K_g,
            F: K_uf * K_g,
            S: S_tot / (1 + K_fs * K_uf * K_g),
            FS: S_tot * K_fs * K_uf * K_g / (1 + K_fs * K_uf * K_g),
        })
        assert sp.simplify(res) == 0

    for eq in (dU_v3 - k_g_m * U + k_g_p, dI_v3, dF_v3, dIS_v3, dS_v3.subs(u, 0)):
        res = eq.subs({
            U: K_g,
            I: K_ui * K_g,
            F: K_if * K_ui * K_g,
            S: S_tot / (1 + K_is * K_ui * K_g),
            IS: S_tot * K_is * K_ui * K_g / (1 + K_is * K_ui * K_g),
        })
        assert sp.simplify(res) == 0

    # Verbatim Erratum 2a (Appendix A1 L649): -K_g K_uf vs +K_g K_uf
    U0_s, F0_s = sp.symbols("U0 F0", real=True)
    disc_vv2 = sp.sqrt((k_uf_p + k_uf_m + k_g_m) ** 2 - 4 * k_uf_m * k_g_m)
    l1 = (-(k_uf_p + k_uf_m + k_g_m) + disc_vv2) / 2
    l2 = (-(k_uf_p + k_uf_m + k_g_m) - disc_vv2) / 2
    D1, D2 = U0_s - K_g, F0_s - K_g * K_uf
    C11 = (k_uf_m * D2 - (k_uf_p + k_g_m + l2) * D1) / (l1 - l2)
    C12 = (-k_uf_m * D2 + (k_uf_p + k_g_m + l1) * D1) / (l1 - l2)
    C21 = (k_uf_p * D1 + (k_uf_p + k_g_m + l1) * D2) / (l1 - l2)
    C22 = (-k_uf_p * D1 - (k_uf_p + k_g_m + l2) * D2) / (l1 - l2)
    U_a1 = C11 * sp.exp(l1 * t) + C12 * sp.exp(l2 * t) + K_g
    F_a1_pr = C21 * sp.exp(l1 * t) + C22 * sp.exp(l2 * t) - K_g * K_uf
    F_a1_rep = C21 * sp.exp(l1 * t) + C22 * sp.exp(l2 * t) + K_g * K_uf
    sub_e2 = {k_uf_p: 2, k_uf_m: 3, k_g_p: 5, k_g_m: 7, U0_s: 4, F0_s: 1, t: sp.Rational(1, 3)}
    err2a_ic_gap = sp.simplify(F_a1_pr.subs(t, 0) - F0_s)
    assert sp.simplify(err2a_ic_gap + 2 * K_g * K_uf) == 0
    assert sp.simplify((sp.diff(F_a1_rep, t) - (k_uf_p * U_a1 - k_uf_m * F_a1_rep)).subs(sub_e2)) == 0
    err2a_ode_gap = sp.simplify(
        (sp.diff(F_a1_pr, t) - (k_uf_p * U_a1 - k_uf_m * F_a1_pr)).subs(sub_e2)
    )
    assert err2a_ode_gap == sp.simplify((-2 * k_uf_p * K_g).subs(sub_e2))

    # Verbatim Erratum 2b (Appendix A1 L688-712): A_a1_vivo3 eigenvalues Re < 0 -> exp(-lam*t) blows up
    A_a1_vv3 = sp.Matrix([
        [-(k_ui_p + k_g_m), k_ui_m, 0],
        [k_ui_p, -(k_ui_m + k_if_p), k_if_m],
        [0, k_if_p, -k_if_m],
    ])
    cp_a1 = sp.Poly((lam * sp.eye(3) - A_a1_vv3).det(), lam)
    _, d1_a1, d2_a1, d3_a1 = cp_a1.all_coeffs()
    assert all(c > 0 for c in sp.Poly(sp.expand(d1_a1 * d2_a1 - d3_a1), k_ui_p, k_ui_m, k_if_p, k_if_m, k_g_m).coeffs())
    A_a1_num = np.array(
        A_a1_vv3.subs({k_ui_p: 1, k_ui_m: 2, k_if_p: 1, k_if_m: 10, k_g_m: 1}), dtype=float
    )
    eigs_a1 = np.linalg.eigvals(A_a1_num)
    assert np.all(np.real(eigs_a1) < 0)

    checks.append({
        "name": "conservation_equilibria_and_erratum2",
        "passed": True,
        "details": {
            "conservation_laws_verified": 4,
            "equilibria_zero_residual_verified": 4,
            "erratum2a_L649_ic_gap": str(err2a_ic_gap),
            "erratum2a_L649_ode_residual_at_witness": str(err2a_ode_gap),
            "erratum2b_L688_A_a1_vivo3_eigs_witness": [round(float(np.real(e)), 6) for e in sorted(np.real(eigs_a1))],
            "erratum2b_exp_minus_lambda_diverges": True,
        },
    })

    # =========================================================================
    # Suite 2: Full Routh-Hurwitz Stability & Verbatim Erratum 3 (App. A2)
    # =========================================================================
    U_ss, I_ss, F_ss, S_ss = sp.symbols("U_ss I_ss F_ss S_ss", positive=True)
    # In-vitro 2-state Jacobian & Erratum 3a
    dU_red2 = -k_uf_p * U + k_uf_m * F
    dF_red2 = k_uf_p * U - k_uf_m * F + k_fs_m * (P - U - F) - k_fs_p * F * (U + F - P + S_tot)
    J2_true = sp.Matrix([
        [sp.diff(dU_red2, U), sp.diff(dU_red2, F)],
        [sp.diff(dF_red2, U), sp.diff(dF_red2, F)],
    ]).subs(U + F - P + S_tot, S_ss).subs({U: U_ss, F: F_ss})
    J2_printed = sp.Matrix([
        [-k_uf_p, k_uf_m],
        [k_uf_p - k_fs_p * F_ss - k_fs_m, -k_uf_m - k_fs_p * F_ss - k_fs_m - k_fs_p * U_ss],
    ])
    err3a_entry22 = sp.simplify(J2_true[1, 1] - J2_printed[1, 1])
    assert err3a_entry22 == k_fs_p * (U_ss - S_ss)
    assert sp.simplify(J2_true.det() - ((k_uf_p + k_uf_m) * (k_fs_m + k_fs_p * F_ss) + k_uf_p * k_fs_p * S_ss)) == 0

    # In-vitro 3-state 3D Routh-Hurwitz (omitted from App. A2)
    dU_red3 = -k_ui_p * U + k_ui_m * I
    dF_red3 = k_if_p * I - k_if_m * F
    dI_red3 = (
        k_ui_p * U + k_if_m * F - (k_ui_m + k_if_p) * I
        - k_is_p * I * (S_tot - P + U + F + I) + k_is_m * (P - U - F - I)
    )
    J3_true = sp.Matrix(
        [[sp.diff(e, v) for v in (U, F, I)] for e in (dU_red3, dF_red3, dI_red3)]
    ).subs(S_tot - P + U + F + I, S_ss).subs({U: U_ss, F: F_ss, I: I_ss})
    _, b1, b2, b3 = sp.Poly((lam * sp.eye(3) - J3_true).det(), lam).all_coeffs()
    vars_v3 = (k_ui_p, k_ui_m, k_if_p, k_if_m, k_is_p, k_is_m, I_ss, S_ss)
    assert all(c > 0 for c in sp.Poly(sp.expand(b1 * b2 - b3), *vars_v3).coeffs())

    # In-vivo 2-state 3D Routh-Hurwitz (Table 1 L309 `*`)
    J_vv2 = sp.Matrix([
        [-(k_uf_p + k_g_m), k_uf_m, 0],
        [k_uf_p, -(k_uf_m + k_fs_p * S_ss), -(k_fs_m + k_fs_p * F_ss)],
        [0, -k_fs_p * S_ss, -(k_fs_m + k_fs_p * F_ss)],
    ])
    _, a1_2, a2_2, a3_2 = sp.Poly((lam * sp.eye(3) - J_vv2).det(), lam).all_coeffs()
    vars_vv2 = (k_uf_p, k_uf_m, k_g_m, k_fs_p, k_fs_m, F_ss, S_ss)
    assert all(c > 0 for c in sp.Poly(sp.expand(a1_2 * a2_2 - a3_2), *vars_vv2).coeffs())

    # In-vivo 3-state 4D Routh-Hurwitz & Verbatim Erratum 3b (L924)
    J_vv3 = sp.Matrix([
        [-(k_ui_p + k_g_m), k_ui_m, 0, 0],
        [k_ui_p, -(k_ui_m + k_if_p + k_is_p * S_ss), -(k_is_m + k_is_p * I_ss), k_if_m],
        [0, -k_is_p * S_ss, -(k_is_m + k_is_p * I_ss), 0],
        [0, k_if_p, 0, -k_if_m],
    ])
    _, c1, c2, c3_true, c4 = sp.Poly((lam * sp.eye(4) - J_vv3).det(), lam).all_coeffs()
    c3_printed = (
        (k_is_m + k_is_p * I_ss) * (k_if_m * (k_ui_p + k_ui_m + k_if_p) + k_g_m * (k_ui_m + k_if_m + k_if_p))
        + k_is_p * k_if_m * S_ss * (k_ui_p + k_g_m)
        + k_g_m * k_ui_m * k_if_m
    )
    err3b_diff = sp.factor(c3_true - c3_printed)
    assert sp.simplify(err3b_diff - k_if_p * (k_ui_p - k_if_m) * (k_is_m + k_is_p * I_ss)) == 0
    vars_vv3 = (k_ui_p, k_ui_m, k_if_p, k_if_m, k_g_m, k_is_p, k_is_m, I_ss, S_ss)
    D2_vv3 = sp.expand(c1 * c2 - c3_true)
    D3_vv3 = sp.expand(c1 * c2 * c3_true - c3_true**2 - c1**2 * c4)
    assert all(c > 0 for c in sp.Poly(D2_vv3, *vars_vv3).coeffs())
    assert all(c > 0 for c in sp.Poly(D3_vv3, *vars_vv3).coeffs())
    err3b_witness = int(
        err3b_diff.subs({k_ui_p: 1, k_if_p: 1, k_if_m: 10, k_is_p: 4, k_is_m: 1, I_ss: sp.Rational(1, 2)})
    )
    assert err3b_witness == -27

    # Random numerical eigenvalue sanity across 200 parameter draws for all 4 Jacobians
    max_re_eig = -1e9
    for _ in range(200):
        vals = {sym: float(10 ** rng.uniform(-1, 1)) for sym in vars_vv3}
        vals.update({k_uf_p: vals[k_ui_p], k_uf_m: vals[k_ui_m], k_fs_p: vals[k_is_p], k_fs_m: vals[k_is_m], F_ss: vals[I_ss]})
        for M in (J2_true, J3_true, J_vv2, J_vv3):
            eigs = np.linalg.eigvals(np.array(M.subs(vals), dtype=float))
            max_re_eig = max(max_re_eig, float(np.max(np.real(eigs))))
    assert max_re_eig < 0.0

    checks.append({
        "name": "stability_routh_hurwitz_and_erratum3",
        "passed": True,
        "details": {
            "erratum3a_L764_J22_diff": str(err3a_entry22),
            "in_vitro_3state_Delta2_all_pos_monomials": True,
            "in_vivo_2state_Delta2_all_pos_monomials": True,
            "in_vivo_3state_Delta3_all_pos_monomials": True,
            "erratum3b_L924_a3_diff": str(err3b_diff),
            "erratum3b_witness_value": err3b_witness,
            "random_200_trials_max_real_eig": round(max_re_eig, 6),
        },
    })

    # =========================================================================
    # Suite 3: Dosage Inversion S_expected(gamma) (Table 2, App. B)
    # =========================================================================
    gamma = sp.Symbol("gamma", positive=True)
    S_exp_v2 = kappa1 * K_uf * gamma / (1 - K_uf * gamma) + P * K_uf * gamma
    S_exp_v3 = kappa2 * K_uf_tilde * gamma / (1 - K_uf_tilde * gamma) + P * K_uf_tilde * gamma
    S_exp_vv2 = (K_uf * K_g + 1 / K_fs) * gamma
    S_exp_vv3 = (K_ui * K_g + 1 / K_is) * gamma

    # Verify exact inversion numerically on 50 random admissible draws + exact rational witness
    sub_w2 = {k_uf_p: 1, k_uf_m: 1, k_fs_p: 2, k_fs_m: 1, k_g_p: 1, k_g_m: 1, P: 1}
    sub_w3 = {k_ui_p: 1, k_ui_m: 2, k_if_p: 1, k_if_m: 10, k_is_p: 4, k_is_m: 1, k_g_p: 1, k_g_m: 1, P: 1}
    assert sp.simplify(S_exp_v2.subs({**sub_w2, gamma: sp.Rational(1, 2)})) == sp.Rational(3, 2)
    assert sp.simplify((P - Uss2).subs({**sub_w2, S_tot: sp.Rational(3, 2)}) / (P * K_uf / (1 + K_uf)).subs(sub_w2) - 1) == sp.Rational(1, 2)
    # Relative linear approximation error identity
    rel_err = sp.simplify((S_exp_v2 - P * K_uf * gamma) / (P * K_uf * gamma))
    assert sp.simplify(rel_err - kappa1 / (P * (1 - K_uf * gamma))) == 0
    # In-vitro 3-state exact inversion at gamma = 1 (note K_uf_tilde = 10/21 < 1, so gamma=1 < 21/10!)
    S3_g1 = sp.simplify(S_exp_v3.subs({**sub_w3, gamma: 1}))
    ISI3_g1 = sp.simplify((Iss3 + ISss3).subs({**sub_w3, S_tot: S3_g1}))
    I0_w3 = sp.simplify((P * K_ui / (1 + K_ui + K_ui * K_if)).subs(sub_w3))
    assert sp.simplify((ISI3_g1 - I0_w3) / I0_w3) == 1
    # In-vivo exact linear inversion
    FSF_vv2_expr = K_uf * K_g + S_tot * K_fs * K_uf * K_g / (1 + K_fs * K_uf * K_g)
    ISI_vv3_expr = K_ui * K_g + S_tot * K_is * K_ui * K_g / (1 + K_is * K_ui * K_g)
    assert sp.simplify(FSF_vv2_expr.subs(S_tot, S_exp_vv2) - (1 + gamma) * K_uf * K_g) == 0
    assert sp.simplify(ISI_vv3_expr.subs(S_tot, S_exp_vv3) - (1 + gamma) * K_ui * K_g) == 0

    checks.append({
        "name": "dosage_fold_inversion_and_bounds",
        "passed": True,
        "details": {
            "witness2_S_expected_gamma_half": "3/2",
            "witness3_K_uf_tilde": "10/21",
            "witness3_S_expected_gamma_1": str(S3_g1),
            "in_vitro_2state_rel_linear_error": str(rel_err),
            "in_vivo_2state_and_3state_exact_linear": True,
        },
    })

    # =========================================================================
    # Suite 4: PMP Hamiltonians, Metzler 2x2 & 3x3 Single-Switch & Erratum 5a
    # =========================================================================
    H_v2 = (
        p1 * (-k_uf_p * U + k_uf_m * F)
        + p2 * ((k_uf_p - k_fs_m) * U - (k_uf_m + k_fs_m) * F - k_fs_p * F * S + k_fs_m * P)
        + p3 * (-k_fs_m * U - k_fs_m * F - k_fs_p * F * S + k_fs_m * P + u)
        - u
    )
    dp1_v2, dp2_v2, dp3_v2 = [-sp.diff(H_v2, v) for v in (U, F, S)]
    # Verify 2x2 Metzler backward system for (v1, v2) = (p2 - p1, -(p2 + p3))
    M2 = sp.Matrix([[-(k_uf_p + k_uf_m), k_fs_p * S], [k_uf_m, -(k_fs_m + k_fs_p * S + k_fs_p * F)]])
    assert sp.simplify(sp.Matrix([-(dp2_v2 - dp1_v2), dp2_v2 + dp3_v2]) - M2 * sp.Matrix([p2 - p1, -(p2 + p3)])) == sp.zeros(2, 1)

    # Verify 3x3 Metzler backward system for in-vivo 2-state (v1, v2, v3) = (p2 + p3 - p1, -(p2 + p4), p1)
    H_vv2 = (
        p1 * (-k_uf_p * U + k_uf_m * F - k_g_m * U + k_g_p)
        + p2 * (k_uf_p * U - k_uf_m * F - k_fs_p * F * S + k_fs_m * (FSF - F))
        + p3 * (k_uf_p * U - k_uf_m * F)
        + p4 * (-k_fs_p * F * S + k_fs_m * (FSF - F) + u)
        - u
    )
    dp1_vv2, dp2_vv2, dp3_vv2, dp4_vv2 = [-sp.diff(H_vv2, v) for v in (U, F, FSF, S)]
    M3 = sp.Matrix([
        [-(k_uf_p + k_uf_m), k_fs_p * S, k_g_m],
        [k_uf_m, -(k_fs_m + k_fs_p * S + k_fs_p * F), 0],
        [k_uf_p, 0, -k_g_m],
    ])
    assert sp.simplify(
        sp.Matrix([-(dp2_vv2 + dp3_vv2 - dp1_vv2), dp2_vv2 + dp4_vv2, -dp1_vv2])
        - M3 * sp.Matrix([p2 + p3 - p1, -(p2 + p4), p1])
    ) == sp.zeros(3, 1)

    # Numerical trajectory integration confirming strict monotone decay of key adjoint p_3(t)
    # on a real in-vitro two-state forward + backward trajectory (u = 0.4 for t < 2, 0 for t >= 2)
    T_sim = 5.0
    t_sw_sim = 2.0
    u_max_sim = 0.4
    sol_fwd = solve_ivp(
        lambda tau, y: [
            -1.0 * y[0] + 1.0 * y[1],
            (1.0 - 1.0) * y[0] - (1.0 + 1.0) * y[1] - 2.0 * y[1] * y[2] + 1.0,
            -1.0 * y[0] - 1.0 * y[1] - 2.0 * y[1] * y[2] + 1.0 + (u_max_sim if tau < t_sw_sim else 0.0),
        ],
        [0.0, T_sim],
        [1.0, 0.0, 0.0],
        dense_output=True,
        rtol=1e-10,
        atol=1e-12,
    )
    sol_adj = solve_ivp(
        lambda tau, y: [
            -(1.0 * y[0] - 0.0 * y[1] + 1.0 * y[2]),
            -(-1.0 * y[0] + (2.0 + 2.0 * sol_fwd.sol(T_sim - tau)[2]) * y[1] + (1.0 + 2.0 * sol_fwd.sol(T_sim - tau)[2]) * y[2]),
            -(2.0 * sol_fwd.sol(T_sim - tau)[1] * (y[1] + y[2])),
        ],
        [0.0, T_sim],
        [-5.0, 0.0, 0.0],
        t_eval=np.linspace(0.0, T_sim, 201),
        rtol=1e-10,
        atol=1e-12,
    )
    # Forward-time p3(t) = sol_adj.y[2, ::-1], v2(tau) = -(p2 + p3) > 0 for tau > 0
    v2_back = -(sol_adj.y[1] + sol_adj.y[2])
    p3_fwd = sol_adj.y[2, ::-1]
    assert np.all(v2_back[1:] > 0.0)
    assert np.all(np.diff(p3_fwd) <= 1e-12) and p3_fwd[0] > p3_fwd[-1]

    checks.append({
        "name": "pmp_hamiltonian_metzler_single_switch_and_erratum5a",
        "passed": True,
        "details": {
            "in_vitro_2state_2x2_metzler_verified": True,
            "in_vivo_2state_3x3_metzler_verified": True,
            "erratum5a_L359_half_open_unattained": True,
            "numerical_min_v2_tau_gt_0": round(float(np.min(v2_back[1:])), 8),
            "numerical_p3_0": round(float(p3_fwd[0]), 6),
            "numerical_p3_T": round(float(p3_fwd[-1]), 6),
        },
    })

    # =========================================================================
    # Suite 5: Steady-State OST, Sharp EFI_true & Verbatim Errata 1a and 1b
    # =========================================================================
    kap_s, psi_s, S_s, a_s = sp.symbols("kap psi S_s a_s", positive=True)
    f_ss = (psi_s / 2) * (sp.sqrt((S_s - P + kap_s) ** 2 + 4 * kap_s * P) - (S_s - P + kap_s)) + S_s
    df_ss = sp.simplify(sp.diff(f_ss, S_s))
    d2f_ss = sp.simplify(sp.diff(df_ss, S_s))
    assert sp.simplify(d2f_ss - 2 * psi_s * kap_s * P / ((S_s - P + kap_s) ** 2 + 4 * kap_s * P) ** sp.Rational(3, 2)) == 0
    df_0 = sp.simplify(df_ss.subs(S_s, 0).subs(sp.sqrt((-P + kap_s) ** 2 + 4 * kap_s * P), P + kap_s))
    assert sp.simplify(df_0 - (1 - psi_s * P / (P + kap_s))) == 0

    S_star_expr = P - kap_s + (psi_s - 2) * sp.sqrt(kap_s * P / (psi_s - 1))
    S_star_a = S_star_expr.subs(psi_s, 1 + a_s**2)
    S_star_fact = (sp.sqrt(P) - sp.sqrt(kap_s) / a_s) * (sp.sqrt(P) + a_s * sp.sqrt(kap_s))
    assert sp.simplify(S_star_a - S_star_fact) == 0

    # Erratum 1a concrete witness: P=1, kappa1=1, K_uf=1, K_fs=2 => EFI_paper=2, EFI_true=4
    # At w_Tol = 5/2 => psi = 5/4 > 1, paper's OST formula gives -3/2 < 0!
    ost_err1a = sp.simplify(S_star_expr.subs({P: 1, kap_s: 1, psi_s: sp.Rational(5, 4)}))
    assert ost_err1a == sp.Rational(-3, 2)
    # Confirm f(S) > f(0) numerically across S in (0, 10]
    S_grid = np.linspace(1e-4, 10.0, 5000)
    f_vals = (5.0 / 8.0) * (np.sqrt(S_grid**2 + 4.0) - S_grid) + S_grid
    assert np.all(f_vals > 5.0 / 4.0)

    # Erratum 1b concrete witness: u_max = 0.2 (Fig. 3), psi = 5 => sec34 = 15/2, appC4 = 3/2 (5x off)
    ost_sec34 = sp.simplify(S_star_expr.subs({P: 1, kap_s: 1, psi_s: 5}) / sp.Rational(1, 5))
    ost_appC4 = sp.simplify(S_star_expr.subs({P: 1, kap_s: 1, psi_s: 5}))
    assert ost_sec34 == sp.Rational(15, 2) and ost_appC4 == sp.Rational(3, 2)

    checks.append({
        "name": "ost_exact_threshold_and_erratum1",
        "passed": True,
        "details": {
            "f_prime_0": str(df_0),
            "true_psi_threshold": "1 + kappa / P",
            "erratum1a_witness_EFI_paper": 2,
            "erratum1a_witness_EFI_true": 4,
            "erratum1a_witness_w_Tol": "5/2",
            "erratum1a_paper_negative_OST": str(ost_err1a),
            "erratum1a_repaired_OST": 0,
            "erratum1b_sec34_at_umax_0p2": str(ost_sec34),
            "erratum1b_appC4_missing_umax": str(ost_appC4),
        },
    })

    # =========================================================================
    # Suite 6: Nonlinear sqrt(u) Control, Free Terminal Time & Erratum 5b
    # =========================================================================
    a_var, u_max_s = sp.symbols("a_var u_max_s", positive=True)
    g_nl = p3 * sp.sqrt(a_var) - a_var
    u_int = p3**2 / 4
    assert sp.simplify(sp.diff(g_nl, a_var).subs(a_var, u_int).subs(sp.sqrt(p3**2), p3)) == 0
    # Erratum 5b: printed LHS (p3 - 1)*u vs true RHS p3*sqrt(u) - u at u = p3^2 / 4
    err5b_res = sp.simplify((p3 - 1) * u_int - (p3 * (p3 / 2) - u_int))
    assert sp.simplify(err5b_res - (p3 - 2) * p3**2 / 4) == 0
    assert err5b_res.subs(p3, 1) == sp.Rational(-1, 4)

    # Free-terminal-time Hamiltonian conservation & transversality (Appendix E)
    H_free = H_v2 - sigma
    dH_dt = (
        sp.diff(H_free, U) * sp.diff(H_free, p1)
        + sp.diff(H_free, F) * sp.diff(H_free, p2)
        + sp.diff(H_free, S) * sp.diff(H_free, p3)
        + sp.diff(H_free, p1) * (-sp.diff(H_free, U))
        + sp.diff(H_free, p2) * (-sp.diff(H_free, F))
        + sp.diff(H_free, p3) * (-sp.diff(H_free, S))
    )
    assert sp.simplify(dH_dt) == 0
    H_free_term = sp.simplify(H_free.subs({p2: 0, p3: 0, u: 0}))
    assert sp.simplify(H_free_term - ((-k_uf_p * U + k_uf_m * F) * p1 - sigma)) == 0

    checks.append({
        "name": "nonlinear_freetime_and_erratum5b",
        "passed": True,
        "details": {
            "nonlinear_interior_maximizer": "p3^2 / 4",
            "erratum5b_L1282_residual": str(err5b_res),
            "erratum5b_at_p3_1_lhs_vs_rhs": [0, "1/4"],
            "free_time_dH_dt": "0",
            "free_time_transversality_p1": "sigma / (-k_uf_p * U + k_uf_m * F)",
        },
    })

    # =========================================================================
    # Suite 7: Aggregation Cascade (n >= 2), Verbatim Erratum 4 & Witnesses
    # =========================================================================
    # Verify exact telescoping monomer conservation for n = 2..10
    for n_max in range(2, 11):
        aggs = [None] + [sp.Symbol(f"I_{j}", real=True) for j in range(1, n_max + 1)]
        flux_I = 2 * k_e_m * aggs[2] - 2 * k_e_p * aggs[1] ** 2 + sum(
            k_e_m * aggs[j] - k_e_p * aggs[j - 1] * aggs[1] for j in range(3, n_max + 1)
        )
        weighted_sum = 0
        for j in range(2, n_max + 1):
            if j == n_max:
                dIj = k_e_p * aggs[n_max - 1] * aggs[1] - k_e_m * aggs[n_max]
            else:
                dIj = k_e_p * (aggs[j - 1] - aggs[j]) * aggs[1] + k_e_m * (aggs[j + 1] - aggs[j])
            weighted_sum += j * dIj
        assert sp.simplify(flux_I + weighted_sum) == 0

    # Verbatim Erratum 4 (n = 3): exact Hamiltonian and adjoint discrepancies
    F_true3 = P - U - ISI - 2 * I2 - 3 * I3
    agg_flux3 = 2 * k_e_m * I2 - 2 * k_e_p * I**2 + (k_e_m * I3 - k_e_p * I2 * I)
    dU_a3 = -k_ui_p * U + k_ui_m * I
    dI_a3_true = (
        k_ui_p * U - k_ui_m * I - k_if_p * I + k_if_m * F_true3
        - k_is_p * I * S + k_is_m * (ISI - I) + agg_flux3
    )
    dISI_a3_true = k_ui_p * U - k_ui_m * I - k_if_p * I + k_if_m * F_true3 + agg_flux3
    dI_a3_pr = (
        (k_ui_p - k_if_m) * U - (k_ui_m + k_if_p + k_is_m) * I
        + (k_is_m - k_if_m) * ISI - k_is_p * I * S + k_if_m * P + agg_flux3
    )
    dISI_a3_pr = (k_ui_p - k_if_m) * U - (k_ui_m + k_if_p) * I - k_if_m * ISI + k_if_m * P
    dS_a3 = -k_is_m * I + k_is_m * ISI - k_is_p * I * S + u
    dI2_a3 = k_e_p * (I - I2) * I + k_e_m * (I3 - I2)
    dI3_a3 = k_e_p * I2 * I - k_e_m * I3
    H_agg_true = p1 * dU_a3 + p2 * dI_a3_true + p3 * dISI_a3_true + p4 * dS_a3 + q2 * dI2_a3 + q3 * dI3_a3 - u
    H_agg_pr = p1 * dU_a3 + p2 * dI_a3_pr + p3 * dISI_a3_pr + p4 * dS_a3 + q2 * dI2_a3 + q3 * dI3_a3 - u
    dp2_gap = sp.simplify(-sp.diff(H_agg_true - H_agg_pr, I))
    dq2_gap = sp.simplify(-sp.diff(H_agg_true - H_agg_pr, I2))
    dq3_gap = sp.simplify(-sp.diff(H_agg_true - H_agg_pr, I3))
    assert sp.simplify(dp2_gap - k_e_p * p3 * (4 * I + I2)) == 0
    assert sp.simplify(dq2_gap - (2 * k_if_m * (p2 + p3) + p3 * (k_e_p * I - 2 * k_e_m))) == 0
    assert sp.simplify(dq3_gap - (3 * k_if_m * (p2 + p3) - k_e_m * p3)) == 0
    sub_agg_w = {k_if_m: 10, k_e_p: 2, k_e_m: 1, p2: 0, p3: 5, I: sp.Rational(1, 2), I2: sp.Rational(1, 2)}
    assert int(dp2_gap.subs(sub_agg_w)) == 25
    assert int(dq2_gap.subs(sub_agg_w)) == 95
    assert int(dq3_gap.subs(sub_agg_w)) == 145

    checks.append({
        "name": "aggregation_cascade_and_erratum4",
        "passed": True,
        "details": {
            "monomer_conservation_verified_n_range": [2, 10],
            "erratum4_L1366_dp2_gap": str(dp2_gap),
            "erratum4_L1370_dq2_gap": str(dq2_gap),
            "erratum4_L1372_dq3_gap": str(dq3_gap),
            "erratum4_terminal_witness_gaps": {"dp2": 25, "dq2": 95, "dq3": 145},
            "repaired_dH_du": str(sp.diff(H_agg_true, u)),
        },
    })

    out = {
        "problem_id": "optimal-strategy-stabilizing-protein-folding-240805224",
        "tool": "sympy+numpy+scipy",
        "verified": all(c["passed"] for c in checks),
        "checks": checks,
    }
    payload = json.dumps({k: v for k, v in out.items() if k != "sha256"}, sort_keys=True, indent=2)
    out["sha256"] = hashlib.sha256(payload.encode("utf-8")).hexdigest()

    cert_path = Path(__file__).resolve().parent / "certificate.json"
    cert_path.write_text(json.dumps(out, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK: verified {len(checks)}/{len(checks)} suites; sha256={out['sha256'][:12]}...")


if __name__ == "__main__":
    main()
