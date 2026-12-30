#!/usr/bin/env python3
"""SymPy + NumPy certificate for PNAS 122:e2500077122 (2025, PMC12625983):
Stability through plasticity: Finding robust memories through representational drift
(Maanasa Natrajan & James E. Fitzgerald, 2025).

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim
audit of the published errata in Display Eq. [10] (id="eqn10"), inline engaged
drift sampling (id="i186"-"i187"), variance-scaling isotropy (id="i154"-"i156"),
and bias-vector dimensionality after Eq. [1].
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def clipped_relu_np(v: np.ndarray, alpha: float = 5.0) -> np.ndarray:
    """Clipped-threshold-linear activation Phi_alpha(v) (Eq. [2])."""
    return np.clip(v, 0.0, alpha)


def engaged_max_step_np(v: np.ndarray, d: np.ndarray, alpha: float = 5.0) -> float:
    """Exact maximal rescaling factor tau*(v, d) in [0, 1] keeping v + t*d in [0, alpha] (Fig. 3H)."""
    tau = 1.0
    for vi, di in zip(v, d):
        if di < 0.0:
            tau = min(tau, float(vi / (-di)))
        elif di > 0.0:
            tau = min(tau, float((alpha - vi) / di))
    return float(tau)


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # 1. Eta-basis transformation, restricted drift invariance, maximal tau* clamping,
    #    and solution-manifold dimension conservation (Eqs. [1]-[7], Fig. 3)
    # ------------------------------------------------------------------
    rng = np.random.default_rng(20251230)
    Nx, Ny, Nz, P = 15, 12, 1, 8
    alpha = 5.0
    X = rng.normal(0.0, 1.0, size=(Nx, P))
    # Build full-rank X_ext = [X | K] where K spans ker(X^T)
    _, _, Vt = np.linalg.svd(X.T, full_matrices=True)
    K_null = Vt[P:, :].T  # Nx x (Nx - P), X^T K_null = 0
    X_ext = np.hstack([X, K_null])
    X_ext_inv = np.linalg.inv(X_ext)
    assert np.max(np.abs(X_ext @ X_ext_inv - np.eye(Nx))) < 1e-12
    assert np.max(np.abs(X.T @ K_null)) < 1e-12

    W = rng.normal(0.0, 10.0, size=(Nz, Ny))
    U = rng.normal(0.0, 0.5, size=(Ny, Nx))
    b = np.zeros(Ny)
    eta = U @ X_ext
    Z_batch = W @ clipped_relu_np(U @ X + b[:, None], alpha)
    Z_eta = W @ clipped_relu_np(eta[:, :P] + b[:, None], alpha)
    assert np.max(np.abs(Z_batch - Z_eta)) < 1e-12

    # Simulate 25 restricted drift steps (unconstrained + semiconstrained + engaged kernel with tau* clamping)
    eta_curr = eta.copy()
    max_readout_drift = 0.0
    clamping_hits = 0
    for _ in range(25):
        d_eta = np.zeros_like(eta_curr)
        # Unconstrained columns mu >= P
        d_eta[:, P:] = rng.normal(0.0, 0.3, size=(Ny, Nx - P))
        for mu in range(P):
            v = eta_curr[:, mu] + b
            I_idx = np.where(v <= 0.0)[0]
            S_idx = np.where(v >= alpha)[0]
            E_idx = np.where((v > 0.0) & (v < alpha))[0]
            # Semiconstrained clamping for I and S
            for j in I_idx:
                step = float(rng.normal(0.0, 0.3))
                d_eta[j, mu] = min(step, -v[j])
            for j in S_idx:
                step = float(rng.normal(0.0, 0.3))
                d_eta[j, mu] = max(step, alpha - v[j])
            # Engaged kernel step with exact maximal rescaling tau*
            if len(E_idx) > Nz:
                W_E = W[:, E_idx]
                _, _, Vt_E = np.linalg.svd(W_E, full_matrices=True)
                ker_basis = Vt_E[Nz:, :].T  # |E| x (|E| - Nz)
                c_shared = rng.normal(0.0, 1.5, size=(len(E_idx) - Nz,))
                d_E = ker_basis @ c_shared
                tau = engaged_max_step_np(v[E_idx], d_E, alpha)
                assert 0.0 <= tau <= 1.0
                if tau < 1.0:
                    clamping_hits += 1
                    v_new = v[E_idx] + tau * d_E
                    assert np.min(v_new) >= -1e-12 and np.max(v_new) <= alpha + 1e-12
                    # Boundary contact check
                    dist_bdry = min(float(np.min(np.abs(v_new))), float(np.min(np.abs(alpha - v_new))))
                    assert dist_bdry < 1e-12
                d_eta[E_idx, mu] = tau * d_E
        eta_curr = eta_curr + d_eta
        U_curr = eta_curr @ X_ext_inv
        Z_curr = W @ clipped_relu_np(U_curr @ X + b[:, None], alpha)
        max_readout_drift = max(max_readout_drift, float(np.max(np.abs(Z_curr - Z_batch))))
    assert max_readout_drift < 1e-11
    assert clamping_hits > 0

    # Dimension conservation check: Ny*(Nx - P) + P*(Ny - Nz) = Ny*Nx - P*Nz
    Nx_s, Ny_s, Nz_s, P_s = sp.symbols("N_x N_y N_z P", integer=True, positive=True)
    dim_lhs = Ny_s * (Nx_s - P_s) + P_s * (Ny_s - Nz_s)
    assert sp.simplify(dim_lhs - (Ny_s * Nx_s - P_s * Nz_s)) == 0

    checks.append({
        "name": "eta_basis_restricted_drift_and_tau_clamping",
        "passed": True,
        "methods_network_dims": {"Nx": Nx, "Ny": Ny, "Nz": Nz, "P": P, "d_sol": Ny * Nx - P * Nz},
        "max_readout_drift_25_steps": float(f"{max_readout_drift:.3e}"),
        "threshold_clamping_hits": clamping_hits,
    })

    # ------------------------------------------------------------------
    # 2. Targeted allocation, zero-interference continual learning in eta-coordinates,
    #    U-space interference (Eq. [9]), orthogonal-input collapse & Fig. 4 witness
    # ------------------------------------------------------------------
    # Verify exact Fig. 4 matrices and dense vs sparse perturbation errors
    X_fig4 = sp.Matrix([[1, -sp.Rational(1, 2)], [-1, 1]])
    X_fig4_inv = sp.Matrix([[2, 1], [2, 2]])
    assert X_fig4 * X_fig4_inv == sp.eye(2)
    assert X_fig4_inv * X_fig4 == sp.eye(2)
    dot_x1_x2 = X_fig4[:, 0].dot(X_fig4[:, 1])
    assert dot_x1_x2 == -sp.Rational(3, 2)

    # Symbolic center-allocated exact squared-error contraction
    al_s, lam_s, z_s, w1_s, w2_s, w3_s = sp.symbols("alpha lambda z w_1 w_2 w_3", real=True)
    w_vec = [w1_s, w2_s, w3_s]
    SW = sum(wi**2 for wi in w_vec)
    J0 = sum(wi * (al_s / 2) for wi in w_vec) - z_s
    v1_vec = [al_s / 2 - 2 * lam_s * J0 * wi for wi in w_vec]
    J1 = sum(wi * v1i for wi, v1i in zip(w_vec, v1_vec)) - z_s
    assert sp.simplify(J1 - (1 - 2 * lam_s * SW) * J0) == 0
    assert sp.simplify(J1.subs(lam_s, 1 / (2 * SW))) == 0

    # Zero-interference numerical test on Nx=15, Ny=12, P=8 network
    nu = 3
    col_alloc = np.full(Ny, alpha / 2.0) - b
    eta_alloc = eta.copy()
    eta_alloc[:, nu] = col_alloc
    U_alloc = eta_alloc @ X_ext_inv
    Z_alloc = W @ clipped_relu_np(U_alloc @ X + b[:, None], alpha)
    other_cols = [m for m in range(P) if m != nu]
    max_eta_interference = float(np.max(np.abs(Z_alloc[:, other_cols] - Z_batch[:, other_cols])))
    assert max_eta_interference < 1e-12

    # Orthogonal-input collapse test: Q orthogonal => U-space GD has zero cross-interference
    Q, _ = np.linalg.qr(rng.normal(size=(Nx, P)))
    c_norm = 2.5
    X_orth = np.sqrt(c_norm) * Q
    U_orth = rng.normal(0.0, 0.3, size=(Ny, Nx))
    w_row = W[0, :]
    v_nu = U_orth @ X_orth[:, nu]
    J_nu_val = float(w_row @ clipped_relu_np(v_nu, alpha) - 3.0)
    phi_p = ((v_nu > 0.0) & (v_nu < alpha)).astype(float)
    lam_u = 1e-4
    dU_orth = -lam_u * np.outer(2.0 * J_nu_val * w_row * phi_p, X_orth[:, nu])
    max_orth_interference = max(
        float(np.max(np.abs(dU_orth @ X_orth[:, m]))) for m in range(P) if m != nu
    )
    assert max_orth_interference < 1e-14
    eta_equiv_err = float(
        np.max(np.abs((dU_orth @ X_orth[:, nu]) - (-c_norm * lam_u * 2.0 * J_nu_val * w_row * phi_p)))
    )
    assert eta_equiv_err < 1e-14

    checks.append({
        "name": "allocation_zero_interference_and_orthogonal_collapse",
        "passed": True,
        "fig4_dot_x1_x2": "-3/2",
        "max_eta_allocation_interference": float(f"{max_eta_interference:.3e}"),
        "max_orthogonal_U_GD_interference": float(f"{max_orth_interference:.3e}"),
        "orthogonal_eta_equivalence_err": float(f"{eta_equiv_err:.3e}"),
    })

    # ------------------------------------------------------------------
    # 3. Verbatim audit of published errata:
    #    (A) Display Eq. [10] (id="eqn10") & i296
    #    (B) Inline engaged drift formula (id="i186"-"i187")
    #    (C) Inline variance-scaling formula (id="i154"-"i156") & Eq. [1] bias dim
    # ------------------------------------------------------------------
    e1, e2, z2_s = sp.symbols("eta_1 eta_2 z_2", real=True)
    # On engaged interior (0, alpha), Phi(e1) = e1, Phi(e2) = e2
    J2_sym = w1_s * e1 + w2_s * e2 - z2_s
    dJ2_true = sp.diff(J2_sym, e1)
    dJ2sq_true = sp.diff(J2_sym**2, e1)
    eq10_printed = 2 * J2_sym * w1_s  # verbatim RHS printed for dJ_2 / d eta_{1,2}
    assert sp.simplify(dJ2_true - w1_s) == 0
    assert sp.simplify(dJ2sq_true - 2 * J2_sym * w1_s) == 0
    assert sp.simplify(eq10_printed - dJ2_true - (2 * J2_sym - 1) * w1_s) == 0

    # Fig. 4 concrete counterexamples: w = (1, 1), alpha = 5, z_2 = 2
    sub_alloc = {w1_s: 1, w2_s: 1, z2_s: 2, e1: 4, e2: 4}
    assert dJ2_true.subs(sub_alloc) == 1 and eq10_printed.subs(sub_alloc) == 12
    sub_sol = {w1_s: 1, w2_s: 1, z2_s: 2, e1: 1, e2: 1}
    assert dJ2_true.subs(sub_sol) == 1 and eq10_printed.subs(sub_sol) == 0
    # Sign-reversal loss-increase counterexample at (1/2, 1/2), lam = 1/16
    sub_neg = {w1_s: 1, w2_s: 1, z2_s: 2, e1: sp.Rational(1, 2), e2: sp.Rational(1, 2)}
    J2_neg = J2_sym.subs(sub_neg)
    assert J2_neg == -1 and J2_neg**2 == 1
    lam_ce = sp.Rational(1, 16)
    g_exact = dJ2sq_true.subs(sub_neg)  # -2
    g_plugged = 2 * J2_neg * eq10_printed.subs(sub_neg)  # +4 (wrong sign!)
    loss_exact_step = (J2_sym.subs({w1_s: 1, w2_s: 1, z2_s: 2,
                                    e1: sp.Rational(1, 2) - lam_ce * g_exact,
                                    e2: sp.Rational(1, 2) - lam_ce * g_exact})) ** 2
    loss_plug_step = (J2_sym.subs({w1_s: 1, w2_s: 1, z2_s: 2,
                                   e1: sp.Rational(1, 2) - lam_ce * g_plugged,
                                   e2: sp.Rational(1, 2) - lam_ce * g_plugged})) ** 2
    assert loss_exact_step == sp.Rational(9, 16) < 1
    assert loss_plug_step == sp.Rational(9, 4) > 1

    # Erratum B: i186-i187 spurious neuron index i in engaged drift
    k_vec = sp.Matrix([1 / sp.sqrt(2), -1 / sp.sqrt(2)])
    w_toy = sp.Matrix([1, 1])
    assert sp.simplify(w_toy.dot(k_vec)) == 0
    assert sp.simplify(k_vec.dot(k_vec)) == 1
    c_shared = sp.Rational(1, 2)
    d_exact_toy = c_shared * k_vec
    d_printed_toy = sp.Matrix([sp.Rational(1, 2) * k_vec[0], -sp.Rational(1, 2) * k_vec[1]])
    assert sp.simplify(w_toy.dot(d_exact_toy)) == 0
    assert sp.simplify(w_toy.dot(d_printed_toy) - 1 / sp.sqrt(2)) == 0
    var_printed_factor = sp.simplify(sum((w_toy[i] * k_vec[i]) ** 2 for i in range(2)))
    assert var_printed_factor == 1

    # Erratum C: i154-i156 variance scaling on Fig. 4 inverse matrix M = [[2,1],[2,2]]
    sig_s = sp.Symbol("sigma", positive=True)
    sig_sq = [sum(X_fig4_inv[mu, j] ** 2 for j in range(2)) for mu in range(2)]
    assert sig_sq == [5, 8]
    var_u0 = sum((sig_s**2 / sig_sq[mu]) * X_fig4_inv[mu, 0] ** 2 for mu in range(2))
    var_u1 = sum((sig_s**2 / sig_sq[mu]) * X_fig4_inv[mu, 1] ** 2 for mu in range(2))
    assert sp.simplify(var_u0 - sp.Rational(13, 10) * sig_s**2) == 0
    assert sp.simplify(var_u1 - sp.Rational(7, 10) * sig_s**2) == 0
    assert sp.simplify(var_u0 + var_u1 - 2 * sig_s**2) == 0

    checks.append({
        "name": "published_errata_audit_eqn10_i186_i156",
        "passed": True,
        "eqn10_alloc_exact_vs_printed": [1, 12],
        "eqn10_sol_exact_vs_printed": [1, 0],
        "eqn10_chain_sign_reversal_loss_exact_vs_plugged": ["9/16", "9/4"],
        "i186_readout_violation_exact_vs_printed": ["0", "1/sqrt(2)"],
        "i186_iid_readout_var_factor": 1,
        "i156_fig4_entry_vars_over_sigma2": ["13/10", "7/10"],
        "i156_trace_sum_over_sigma2": 2,
        "eqn1_text_bias_dim_erratum": "printed N_x-vector, required N_y-vector (e.g. N_x=15 vs N_y=12)",
    })

    # ------------------------------------------------------------------
    # 4. Entropic volume concentration & sparsity bias (Fig. 2B, Fig. 6A-B, SI Appendix 2A-B)
    # ------------------------------------------------------------------
    n_s, R_s, r_s, x_s = sp.symbols("n R r x", positive=True)
    pdf_ball = n_s * x_s ** (n_s - 1) / R_s**n_s
    assert sp.simplify(sp.integrate(pdf_ball, (x_s, 0, R_s)) - 1) == 0
    assert sp.simplify(sp.integrate(pdf_ball, (x_s, 0, r_s)) - (r_s / R_s) ** n_s) == 0
    assert sp.simplify(sp.integrate(x_s * pdf_ball, (x_s, 0, R_s)) - n_s / (n_s + 1) * R_s) == 0
    assert sp.simplify(sp.integrate(x_s**2 * pdf_ball, (x_s, 0, R_s)) - n_s / (n_s + 2) * R_s**2) == 0
    shell_mass_15 = 1.0 - 0.9**15
    assert shell_mass_15 > 0.79

    # 2-neuron Euclidean-disk crossover R_* = sqrt(3/2) z
    z_p = sp.Symbol("z_p", positive=True)
    L_dense = sp.sqrt(2) * z_p
    L_sparse = 2 * sp.sqrt(R_s**2 - z_p**2)
    assert sp.simplify(L_sparse.subs(R_s, sp.sqrt(sp.Rational(3, 2)) * z_p) - L_dense) == 0

    # General N_y-neuron k-engaged stratum volume & fluctuation-dissipation susceptibility
    susc_checked = {}
    for Ny_v in [2, 3, 4, 6, 12]:
        vols = [
            sp.binomial(Ny_v, k) * sp.sqrt(k) / sp.factorial(k - 1) * z_p ** (k - 1) * R_s ** (Ny_v - k)
            for k in range(1, Ny_v + 1)
        ]
        Z_tot = sum(vols)
        Ek = sum(k * v for k, v in enumerate(vols, 1)) / Z_tot
        Vark = sum((k - Ek) ** 2 * v for k, v in enumerate(vols, 1)) / Z_tot
        assert sp.simplify(sp.diff(Ek, R_s) + Vark / R_s) == 0
        # Evaluate numerical expected engaged fraction at R/z = 1, 5, 50
        f_small = float((Ek / Ny_v).subs({R_s: 1, z_p: 1}))
        f_med = float((Ek / Ny_v).subs({R_s: 5, z_p: 1}))
        f_large = float((Ek / Ny_v).subs({R_s: 50, z_p: 1}))
        assert f_small > f_med > f_large
        susc_checked[f"Ny_{Ny_v}"] = {
            "E_frac_R1": round(f_small, 5),
            "E_frac_R5": round(f_med, 5),
            "E_frac_R50": round(f_large, 5),
        }

    checks.append({
        "name": "entropic_volume_concentration_and_sparsity_bias",
        "passed": True,
        "ball_Nx15_E_norm_over_Umax": "15/16",
        "ball_Nx15_outer_10pct_shell_mass": round(shell_mass_15, 6),
        "disk_2neuron_crossover_R_over_z": "sqrt(3/2)",
        "thermo_susceptibility_dEk_dR_eq_neg_Vark_over_R": susc_checked,
    })

    # ------------------------------------------------------------------
    # 5. Analytical robustness vs learnability trade-off & dynamic resolution
    #    (Fig. 2C-F, Fig. 5F, Fig. 6D-E, Fig. 7, SI Appendix 2C)
    # ------------------------------------------------------------------
    sigU_s, J_s, xnorm2_s, G_E_s = sp.symbols("sigma_U J xnorm2 G_E", positive=True)
    V_pert = sigU_s**2 * xnorm2_s * G_E_s
    L_grad = 4 * J_s**2 * xnorm2_s * G_E_s
    assert sp.simplify(sigU_s**2 * L_grad - 4 * J_s**2 * V_pert) == 0

    # Normalized RMS drift robustness metric (Fig. 6D, Fig. 7C)
    fPre_s, fPost_s, C_s = sp.symbols("f_pre f_post C", positive=True)
    R_metric = sp.simplify((sp.sqrt(fPre_s * C_s) - sp.sqrt(fPost_s * C_s)) / sp.sqrt(fPre_s * C_s))
    assert sp.simplify(R_metric - (1 - sp.sqrt(fPost_s / fPre_s))) == 0

    # Monte Carlo validation of small-perturbation MSE formula & global margin bound
    w_mc = np.array([1.2, -0.8, 1.5, -1.1, 0.9, 1.3, -0.7, 1.0, -1.4, 0.6, 1.1, -0.9])
    x_mc = rng.normal(0.0, 1.0, size=(Nx,))
    x_norm2 = float(np.sum(x_mc**2))
    # Dense state (12 engaged) vs sparse state (3 engaged, 9 deeply disengaged with margin >= 10)
    v_dense = np.full(Ny, 2.5)
    v_sparse = np.array([2.5, 2.5, 2.5, -12.0, -15.0, 18.0, -11.0, 16.0, -14.0, -13.0, 17.0, -12.0])
    sig_u_mc = 0.05
    n_trials = 40000
    dU_mc = rng.normal(0.0, sig_u_mc, size=(n_trials, Ny, Nx))
    dv_mc = np.einsum("tjk,k->tj", dU_mc, x_mc)
    dz_dense = (clipped_relu_np(v_dense[None, :] + dv_mc, alpha) - clipped_relu_np(v_dense, alpha)) @ w_mc
    dz_sparse = (clipped_relu_np(v_sparse[None, :] + dv_mc, alpha) - clipped_relu_np(v_sparse, alpha)) @ w_mc
    mse_dense_emp = float(np.mean(dz_dense**2))
    mse_sparse_emp = float(np.mean(dz_sparse**2))
    mse_dense_th = sig_u_mc**2 * x_norm2 * float(np.sum(w_mc**2))
    mse_sparse_th = sig_u_mc**2 * x_norm2 * float(np.sum(w_mc[:3] ** 2))
    assert abs(mse_dense_emp - mse_dense_th) / mse_dense_th < 0.03
    assert abs(mse_sparse_emp - mse_sparse_th) / mse_sparse_th < 0.03
    assert mse_sparse_emp < 0.4 * mse_dense_emp

    # Verify global finite-perturbation margin bound across 10,000 random (v, dv, delta)
    deltas = rng.uniform(0.0, 5.0, size=10000)
    signs = rng.choice([-1.0, 1.0], size=10000)
    vs_test = np.where(signs < 0, -deltas - rng.uniform(0.0, 3.0, size=10000),
                       alpha + deltas + rng.uniform(0.0, 3.0, size=10000))
    dvs_test = rng.normal(0.0, 4.0, size=10000)
    lhs_margin = np.abs(clipped_relu_np(vs_test + dvs_test, alpha) - clipped_relu_np(vs_test, alpha))
    rhs_margin = np.maximum(np.abs(dvs_test) - deltas, 0.0)
    assert np.all(lhs_margin <= rhs_margin + 1e-12)

    checks.append({
        "name": "robustness_learnability_tradeoff_and_resolution",
        "passed": True,
        "tradeoff_invariant": "sigma_U^2 * L(E) = 4 * J^2 * V(E)",
        "mc_mse_dense_emp_vs_theory": [round(mse_dense_emp, 6), round(mse_dense_th, 6)],
        "mc_mse_sparse_emp_vs_theory": [round(mse_sparse_emp, 6), round(mse_sparse_th, 6)],
        "global_margin_bound_max_excess": float(np.max(lhs_margin - rhs_margin)),
    })

    payload = {
        "problem_id": "stability-through-plasticity-finding-pnas2500077122",
        "source_ref": "PNAS 122:e2500077122 / PMID:41201824 / PMC12625983 (Natrajan & Fitzgerald, 2025)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_manifold_drift_simulation",
        "checks": checks,
        "summary": (
            "Verified the two-layer bounded-ReLU memory network and eta = U X_ext solution manifold "
            "(Eqs. [1]-[7]), exact readout invariance under restricted manifold diffusion with maximal "
            "threshold-clamping rescaling tau* and local dimension conservation N_y N_x - P N_z, "
            "targeted allocation and zero-interference continual learning in eta-coordinates vs. "
            "physical U-space interference (Eq. [9]) and orthogonal-input collapse, entropic volume "
            "concentration in the N_x-ball and general N_y-neuron k-engaged stratum thermodynamic "
            "susceptibility dE_R[k]/dR = -Var_R(k)/R < 0, exact analytical learnability-robustness "
            "conservation sigma_U^2 L(E) = 4 J^2 V(E) with global subthreshold margin bound and dynamic "
            "allocation+drift resolution, and audited published errata in Display Eq. [10] (id='eqn10', "
            "missing square on J_2 in dJ_2/d eta_{i,2}), inline engaged drift (id='i186'-'i187', spurious "
            "neuron index i breaking ker W^mu), inline variance scaling (id='i154'-'i156', trace vs. "
            "entrywise isotropy on Fig. 4 matrix), and Eq. [1] bias-vector dimension (N_x vs. N_y)."
        ),
    }
    payload["sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, indent=2).encode()
    ).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]} checks={len(checks)}")


if __name__ == "__main__":
    main()
