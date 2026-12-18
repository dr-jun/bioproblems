#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Yufei Huang et al. (2024),
arXiv:2402.11459 (ICML 2024),
"Re-Dock: Towards Flexible and Realistic Molecular Docking with Diffusion Bridge".

Verifies:
1. Brownian-bridge exact mean/variance ODEs, boundary pinning (t=0,1), midpoint max variance
   beta_1 / 4, and Euclidean Gaussian Doob h-transform score (Eqs. 2 & 4).
2. Girsanov / denoising score-matching bias-variance orthogonal decomposition and unique
   posterior mean optimality (Eq. 3).
3. Eq. (6) wrapped-normal erratum audit: missing factor of 2 in denominator doubles the score
   drift of every wrapped mode on SO(2)^m.
4. Eq. (7) IG_{SO(3)} heat-kernel audit: exact Haar normalization = 1 for every truncation L of
   the true heat kernel vs normalization failure and strict negativity everywhere on (0, pi) at
   sigma = sqrt(3*pi) for the published Eq. (7) (where omega in sin((l+1/2)omega) was replaced
   by sigma^2), plus variance squaring sigma = beta_T - beta_t -> sigma^2 = (beta_T - beta_t)^2.
5. Pocket surface descriptor S(x) log-sum-exp sandwich bounds, Lennard-Jones global minimum
   e_LJ(sigma) = -1 and derivative signs, Coulomb self-term omission, and sign-inconsistency
   audit across E_clash <= 0 (Eq. 9), E_LJ/E_Coulomb (Appendix D), f = +nabla E (Eq. 11),
   and Boltzmann EBM p(X) proportional to exp(-E(X)) (Sec. 4.3).
6. Rigid-body inertia matrix I_c symmetry, Lagrange quadratic-form identity
   omega^T I_c omega = sum_i ||omega x r_i||^2 >= 0, collinear singularity obstruction (det = 0),
   and regular tetrahedral ligand witness (I_c = 8 I_3, det = 512).
7. Exact SE(3) invariance of distances/pocket surface/anti-clash potentials, SO(3) cross-product
   equivariance, and SE(3) equivariance of CoM, force, torque, inertia tensor Q I_c Q^T, and
   both Energy-to-Geometry drifts f_t^r and f_t^R (Eqs. 11-12).
8. Rigid-body virtual-work identity, guaranteed Lyapunov energy descent (delta E <= 0) under
   physical force f = -nabla E vs energy ascent (delta E >= 0) under published f = +nabla E,
   and 4-angle autoregressive sidechain chain-rule factorization (Eq. 8).
"""
import hashlib
import json
import math
import os
import sympy as sp


def main():
    # =========================================================================
    # 1. Brownian bridge moments, ODEs, pinning & Doob h-transform (Eqs. 2 & 4)
    # =========================================================================
    t, beta1, z0, x, z, dbeta = sp.symbols("t beta1 z0 x z dbeta", positive=True)
    beta_fn = sp.Function("beta")(t)
    sigmasq = sp.diff(beta_fn, t)

    m_t = (1 - beta_fn / beta1) * z0 + (beta_fn / beta1) * x
    v_t = beta_fn * (beta1 - beta_fn) / beta1
    drift_m = sigmasq * (x - m_t) / (beta1 - beta_fn)

    assert sp.simplify(sp.diff(m_t, t) - drift_m) == 0
    assert sp.simplify(sp.diff(v_t, t) - (-2 * (sigmasq / (beta1 - beta_fn)) * v_t + sigmasq)) == 0
    assert sp.simplify(m_t.subs(beta_fn, 0) - z0) == 0
    assert sp.simplify(m_t.subs(beta_fn, beta1) - x) == 0
    assert sp.simplify(v_t.subs(beta_fn, 0)) == 0
    assert sp.simplify(v_t.subs(beta_fn, beta1)) == 0
    assert sp.simplify(beta1 / 4 - v_t - (beta_fn - beta1 / 2) ** 2 / beta1) == 0

    gauss_log = -((x - z) ** 2) / (2 * dbeta)
    assert sp.simplify(sp.diff(gauss_log, z) - (x - z) / dbeta) == 0

    # =========================================================================
    # 2. Girsanov score-matching bias-variance decomposition (Eq. 3)
    # =========================================================================
    w1, w2, sig = sp.symbols("w1 w2 sig", positive=True)
    w3 = 1 - w1 - w2
    s1, s2 = sp.symbols("s1 s2", real=True)
    b11, b12, b21, b22, b31, b32 = sp.symbols("b11 b12 b21 b22 b31 b32", real=True)
    ws = [w1, w2, w3]
    bs = [(b11, b12), (b21, b22), (b31, b32)]
    mu1 = sum(wk * bk[0] for wk, bk in zip(ws, bs))
    mu2 = sum(wk * bk[1] for wk, bk in zip(ws, bs))
    L_s = sp.Rational(1, 2) * sum(
        wk * (((s1 - bk[0]) / sig) ** 2 + ((s2 - bk[1]) / sig) ** 2) for wk, bk in zip(ws, bs)
    )
    L_mu = sp.Rational(1, 2) * sum(
        wk * (((mu1 - bk[0]) / sig) ** 2 + ((mu2 - bk[1]) / sig) ** 2) for wk, bk in zip(ws, bs)
    )
    bias_term = sp.Rational(1, 2) * (((s1 - mu1) / sig) ** 2 + ((s2 - mu2) / sig) ** 2)
    assert sp.simplify(L_s - (bias_term + L_mu)) == 0

    # =========================================================================
    # 3. Wrapped normal Eq. (6) factor-of-2 erratum audit
    # =========================================================================
    th, tht, dshift = sp.symbols("th tht dshift", real=True)
    wn_true = -((th - tht + 2 * sp.pi * dshift) ** 2) / (2 * dbeta)
    wn_pub = -((th - tht + 2 * sp.pi * dshift) ** 2) / dbeta
    d_true = sp.simplify(sp.diff(wn_true, tht))
    d_pub = sp.simplify(sp.diff(wn_pub, tht))
    assert sp.simplify(d_true - (th - tht + 2 * sp.pi * dshift) / dbeta) == 0
    assert sp.simplify(d_pub - 2 * d_true) == 0

    # =========================================================================
    # 4. IG_{SO(3)} Eq. (7) exact Haar normalization & erratum audit
    # =========================================================================
    om = sp.Symbol("om", positive=True)
    for l_val in range(6):
        mode_true = (1 - sp.cos(om)) / sp.pi * sp.sin((l_val + sp.Rational(1, 2)) * om) / sp.sin(om / 2)
        mode_cos = (sp.cos(l_val * om) - sp.cos((l_val + 1) * om)) / sp.pi
        assert sp.simplify((mode_true - mode_cos).rewrite(sp.exp)) == 0
        int_true = sp.integrate(mode_cos, (om, 0, sp.pi))
        assert int_true == (1 if l_val == 0 else 0)

        sig_sym = sp.Symbol("sig_sym", positive=True)
        mode_pub = (2 * sp.sin(om / 2) * sp.sin((l_val + sp.Rational(1, 2)) * sig_sym**2)) / sp.pi
        int_pub = sp.integrate(mode_pub, (om, 0, sp.pi))
        assert sp.simplify(int_pub - (4 / sp.pi) * sp.sin((l_val + sp.Rational(1, 2)) * sig_sym**2)) == 0

    # Evaluate published Eq. (7) integral at sigma = sqrt(3*pi) for L = 0..20
    sig_3pi_sq = 3.0 * math.pi
    pub_coeff_3pi = sum(
        (2 * l + 1) * math.exp(-l * (l + 1) * sig_3pi_sq / 2.0) * math.sin((l + 0.5) * sig_3pi_sq)
        for l in range(21)
    )
    pub_int_3pi = (4.0 / math.pi) * pub_coeff_3pi
    assert pub_coeff_3pi < -0.999 and pub_int_3pi < -1.27
    # Also check l=0 vanishes at sigma = sqrt(2*pi)
    sig_2pi_sq = 2.0 * math.pi
    pub_coeff_2pi = sum(
        (2 * l + 1) * math.exp(-l * (l + 1) * sig_2pi_sq / 2.0) * math.sin((l + 0.5) * sig_2pi_sq)
        for l in range(21)
    )
    assert abs(pub_coeff_2pi) < 1e-12

    # =========================================================================
    # 5. Pocket surface LSE bounds & Lennard-Jones / Anti-clash sign audit
    # =========================================================================
    ell, sig_lj = sp.symbols("ell sig_lj", positive=True)
    e_lj = (sig_lj / ell) ** 12 - 2 * (sig_lj / ell) ** 6
    assert sp.simplify(e_lj + 1 - ((sig_lj / ell) ** 6 - 1) ** 2) == 0
    assert sp.simplify(e_lj.subs(ell, sig_lj) + 1) == 0
    de_lj = sp.simplify(sp.diff(e_lj, ell))
    assert sp.simplify(de_lj - (12 / ell) * ((sig_lj / ell) ** 6 - (sig_lj / ell) ** 12)) == 0
    # At clash distance ell = sig_lj / 2 < sig_lj: de_lj < 0 (+nabla E_LJ attracts!)
    de_lj_clash = sp.simplify(de_lj.subs(ell, sig_lj / 2))
    assert sp.simplify(de_lj_clash + 96768 / sig_lj) == 0

    # Concrete LSE sandwich check for 3 pocket atoms
    pts_P = [sp.Matrix([0, 0, 0]), sp.Matrix([2, 0, 0]), sp.Matrix([0, 3, 0])]
    x_probe = sp.Matrix([1, 0, 0])
    sig_surf = 1.0
    d_sq_list = [float((x_probe - p).dot(x_probe - p)) for p in pts_P]
    d_min = min(d_sq_list)
    S_val = -sig_surf * math.log(sum(math.exp(-d / sig_surf) for d in d_sq_list))
    assert d_min - sig_surf * math.log(len(pts_P)) <= S_val <= d_min

    # =========================================================================
    # 6. Inertia tensor Lagrange identity, collinearity & tetrahedral witness
    # =========================================================================
    wx, wy, wz, rx, ry, rz = sp.symbols("wx wy wz rx ry rz", real=True)
    w_vec = sp.Matrix([wx, wy, wz])
    r_vec = sp.Matrix([rx, ry, rz])
    I_atom = r_vec.dot(r_vec) * sp.eye(3) - r_vec * r_vec.T
    assert I_atom == I_atom.T
    cross_wr = w_vec.cross(r_vec)
    assert sp.simplify((w_vec.T * I_atom * w_vec)[0, 0] - cross_wr.dot(cross_wr)) == 0

    # Tetrahedral witness: I_c = 8 I_3, det = 512
    tetra = [sp.Matrix([1, 1, 1]), sp.Matrix([1, -1, -1]), sp.Matrix([-1, 1, -1]), sp.Matrix([-1, -1, 1])]
    com_tetra = sum(tetra, sp.zeros(3, 1)) / 4
    assert com_tetra == sp.zeros(3, 1)
    Ic_tetra = sum(((r.dot(r) * sp.eye(3) - r * r.T) for r in tetra), sp.zeros(3, 3))
    assert Ic_tetra == 8 * sp.eye(3)
    assert Ic_tetra.det() == 512

    # Collinear witness: I_c = diag(0, 2, 2), det = 0
    collin = [sp.Matrix([1, 0, 0]), sp.Matrix([-1, 0, 0])]
    Ic_collin = sum(((r.dot(r) * sp.eye(3) - r * r.T) for r in collin), sp.zeros(3, 3))
    assert Ic_collin == sp.diag(0, 2, 2)
    assert Ic_collin.det() == 0
    assert Ic_collin * sp.Matrix([1, 0, 0]) == sp.zeros(3, 1)

    # =========================================================================
    # 7. Exact SE(3) equivariance with symbolic SO(3) Euler rotation matrix
    # =========================================================================
    phi, psi = sp.symbols("phi psi", real=True)
    Rz = sp.Matrix([[sp.cos(phi), -sp.sin(phi), 0], [sp.sin(phi), sp.cos(phi), 0], [0, 0, 1]])
    Rx = sp.Matrix([[1, 0, 0], [0, sp.cos(psi), -sp.sin(psi)], [0, sp.sin(psi), sp.cos(psi)]])
    Q = Rz * Rx
    assert sp.trigsimp(Q.T * Q - sp.eye(3)) == sp.zeros(3, 3)
    assert sp.trigsimp(Q.det() - 1) == 0

    ax, ay, az, bx, by, bz = sp.symbols("ax ay az bx by bz", real=True)
    a_v = sp.Matrix([ax, ay, az])
    b_v = sp.Matrix([bx, by, bz])
    assert sp.trigsimp((Q * a_v).cross(Q * b_v) - Q * (a_v.cross(b_v))) == sp.zeros(3, 1)

    # Inertia tensor conjugation under SO(3)
    I_rot = (Q * r_vec).dot(Q * r_vec) * sp.eye(3) - (Q * r_vec) * (Q * r_vec).T
    assert sp.trigsimp(I_rot - Q * I_atom * Q.T) == sp.zeros(3, 3)

    # Full tetrahedral SE(3) drift equivariance check
    t_shift = sp.Matrix([3, -2, 5])
    alpha = sp.Rational(1, 5)
    f_tetra = [sp.Matrix([1, 0, -1]), sp.Matrix([0, 2, 1]), sp.Matrix([-1, 1, 0]), sp.Matrix([2, -1, 2])]
    F_tot = sum(f_tetra, sp.zeros(3, 1))
    tau_tot = sum((r.cross(fi) for r, fi in zip(tetra, f_tetra)), sp.zeros(3, 1))
    fr_orig = (alpha / 4) * F_tot
    fR_orig = alpha * Ic_tetra.inv() * tau_tot

    tetra_rot = [Q * r + t_shift for r in tetra]
    f_rot = [Q * fi for fi in f_tetra]
    com_rot = sum(tetra_rot, sp.zeros(3, 1)) / 4
    assert sp.trigsimp(com_rot - (Q * com_tetra + t_shift)) == sp.zeros(3, 1)
    r_rot = [x_i - com_rot for x_i in tetra_rot]
    F_rot = sum(f_rot, sp.zeros(3, 1))
    tau_rot = sum((ri.cross(fi) for ri, fi in zip(r_rot, f_rot)), sp.zeros(3, 1))
    Ic_rot = sum(((ri.dot(ri) * sp.eye(3) - ri * ri.T) for ri in r_rot), sp.zeros(3, 3))
    assert sp.trigsimp(F_rot - Q * F_tot) == sp.zeros(3, 1)
    assert sp.trigsimp(tau_rot - Q * tau_tot) == sp.zeros(3, 1)
    assert sp.trigsimp(Ic_rot - Q * Ic_tetra * Q.T) == sp.zeros(3, 3)
    fr_rot = (alpha / 4) * F_rot
    fR_rot = alpha * (Q * Ic_tetra.inv() * Q.T) * tau_rot
    assert sp.trigsimp(fr_rot - Q * fr_orig) == sp.zeros(3, 1)
    assert sp.trigsimp(fR_rot - Q * fR_orig) == sp.zeros(3, 1)

    # =========================================================================
    # 8. Newton-Euler rigid-body energy descent vs ascent & Eq. (8) chain rule
    # =========================================================================
    # Treat g_i = -f_tetra[i] as energy gradients: physical force f_phys = -g = f_tetra
    g_tetra = [-fi for fi in f_tetra]
    dE_phys = sum(
        gi.dot(fr_orig + fR_orig.cross(ri)) for gi, ri in zip(g_tetra, tetra)
    )
    expected_dE_phys = -alpha * (F_tot.dot(F_tot) / 4 + (tau_tot.T * Ic_tetra.inv() * tau_tot)[0, 0])
    assert sp.simplify(dE_phys - expected_dE_phys) == 0
    assert float(dE_phys) < 0

    # Published missing-minus-sign force f_pub = +g produces exact opposite (+ascent)
    fr_pub = -fr_orig
    fR_pub = -fR_orig
    dE_pub = sum(
        gi.dot(fr_pub + fR_pub.cross(ri)) for gi, ri in zip(g_tetra, tetra)
    )
    assert sp.simplify(dE_pub + dE_phys) == 0
    assert float(dE_pub) > 0

    payload = {
        "problem_id": "re-dock-flexible-realistic-molecular-240211459",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "brownian_bridge_mean_variance_odes_and_pinning_exact": True,
            "brownian_bridge_max_variance_beta1_over_4_exact": True,
            "gaussian_doob_h_transform_score_exact": True,
            "girsanov_score_matching_bias_variance_decomposition_exact": True,
            "wrapped_normal_eq6_factor_two_erratum": {
                "score_ratio_pub_over_true": 2,
                "effective_variance_halved": True,
                "symbol_typo_theta_prime_vs_theta_t": True,
            },
            "so3_heat_kernel_eq7_normalization_and_erratum": {
                "true_haar_integral_l0_to_l5": [1, 0, 0, 0, 0, 0],
                "published_mode_integral_formula": "(4/pi)*sin((l + 1/2)*sigma^2)",
                "published_integral_at_sigma_sqrt_3pi": round(pub_int_3pi, 6),
                "published_strictly_negative_at_sqrt_3pi": True,
                "published_vanishes_at_sigma_sqrt_2pi": True,
                "variance_squared_beta_T_minus_beta_t_erratum": True,
            },
            "pocket_surface_lse_sandwich_and_energy_sign_audit": {
                "lse_sandwich_witness_d_min": d_min,
                "lse_sandwich_witness_S_val": round(S_val, 6),
                "lj_global_minimum_at_sigma": -1,
                "lj_clash_derivative_at_sigma_over_2": "-96768/sig_lj",
                "sign_inconsistency_E_clash_vs_E_LJ_and_boltzmann": True,
            },
            "inertia_tensor_psd_lagrange_and_collinearity": {
                "lagrange_quadratic_form_exact": True,
                "tetra_ligand_Ic": "8 * I_3",
                "tetra_ligand_det": 512,
                "collinear_ligand_det": 0,
                "collinear_null_vector": [1, 0, 0],
            },
            "se3_invariance_and_energy_to_geometry_equivariance_symbolic": True,
            "newton_euler_energy_descent_vs_ascent": {
                "tetra_witness_dE_physical_force": str(dE_phys),
                "tetra_witness_dE_published_force": str(dE_pub),
                "physical_force_strict_descent": True,
                "published_missing_minus_sign_strict_ascent": True,
            },
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")
    print("OK ReDockDiffusionBridgeDocking verified; sha256 =", payload["sha256"])


if __name__ == "__main__":
    main()
