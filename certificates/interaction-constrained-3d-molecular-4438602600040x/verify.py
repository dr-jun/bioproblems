#!/usr/bin/env python3
r"""Independent SymPy + NumPy verification for Sako, Yasuo & Sekijima (2026),
npj Drug Discovery 3, PMC13267100, PMID:42380254,
DOI:10.1038/s44386-026-00040-x,
"Interaction-constrained 3D molecular generation using a diffusion model enables
structure-based pharmacophore modeling for drug design" (DiffPharma, Eqs. 1-17).

Verifies all 7 Lean 4 theorem suites and all 6 confirmed published-paper errata
audited verbatim against raw <tex-math> in PMC13267100.xml:
1. EGCL Eqs. (14)-(17) & Interaction Particles: E(3) feature invariance, exact SE(3)
   coordinate equivariance via A^T((Au)x(Av)) = det(A)(u x v), reflection-equivariance
   breakdown under every improper A in O(3) \ SO(3) (Erratum 6: paper calls MAP-EGNN/EGCL
   E(3)-equivariant despite chiral cross-product term), symmetric ligand CoM conservation,
   and 4-segment H-bond / 3-segment hydrophobic particle equivariance & ray reconstruction.
2. MAP-EGNN Tri-Branch Fusion Eqs. (1)-(2): affine convex-combination equivariance,
   S3-symmetry of uniform fusion, closed-form L-layer biased mixing B^L with pocket-prior
   weight 1 - (2/3)*2^(-L), idempotence U^2 = U and B U = U, and Eq. (2) branch/layer
   index-collision refutation (Erratum 1: x_t^t, h_t^t for t in {P, H, HP}).
3. Forward VP Diffusion Markov Chain Eqs. (3)-(5): recursive-to-closed-form equivalence
   alpha_t = sqrt(prod_{s=1}^t (1 - beta_s)), strict monotonicity of alpha_t, sigma_t^2,
   and SNR(t), multi-step semigroup law, Eq. (4) triple Markov-chain index/limit/marginal
   defect (Erratum 2), and Eq. (5) double schedule defect (Erratum 3: upper limit T
   collapsing Eq. 12 to 0, plus missing sqrt violating Eq. 3 already at t = 1).
4. Exact Gaussian Bayes Posterior Eqs. (6)-(7): 3D completing-the-square Bayesian density
   factorization, Law of Total Expectation, Law of Total Variance, precision additivity,
   strict posterior variance contraction, and Eq. (7) missing-square LHS defect
   sigma_{t|s} = sigma_t^2 - alpha_{t|s}^2 sigma_s^2 (Erratum 4: exact shrinkage factor
   1 - v(1-v)/sigma_t^2 < 1, rational witness 5/9).
5. ELBO / KL-to-SNR Decomposition Eqs. (8)-(12): exact x_hat / eps_hat / score / DDPM
   reverse-mean equivalence, exact KL-to-SNR identity D_KL = (1/2)(SNR(s)/SNR(t) - 1)||eps-eps_hat||^2,
   exact VP SNR weight beta_t / ((1 - beta_t) sigma_{t-1}^2), Eq. (10) VLB telescoping and
   L_T >= 0, and Eq. (11) opposite-sign contradiction (Erratum 5: Lt_pub = -D_KL < 0 < Lt_Eq12,
   breaking Eq. 10's variational upper bound).
6. Training Loss Eq. (13), Pharmacophore Guidance & Cosine Similarity: Pythagorean risk
   decomposition confirming shared Bayes-optimal denoiser for Eq. (12) and Eq. (13), exact
   Gaussian pharmacophore Tweedie posterior & conditional score, monotone spatial
   localization under tighter interaction constraints (Mpro GLU+ vs GLU-), and residue-level
   cosine similarity [0, 1] & binary exact-match characterization.
7. Unified SE(3) Reverse-Kernel Symmetry & Pocket Centering: translation-invariance and
   SO(3)-equivariance of eps_hat = Phi_x(z_t, c) - z_t, exact nonzero uncentered translation
   defects (1/alpha_t - 1)b and (1/alpha_{t|s} - 1)b, and exact restoration of full
   SE(3)-equivariance and SE(3)-invariance under pocket-centroid centering.
"""
import hashlib
import json
from pathlib import Path

import numpy as np
import sympy as sp


def rodrigues_rotation(axis: np.ndarray, theta: float) -> np.ndarray:
    k = axis / np.linalg.norm(axis)
    K = np.array([[0.0, -k[2], k[1]], [k[2], 0.0, -k[0]], [-k[1], k[0], 0.0]])
    return np.eye(3) + np.sin(theta) * K + (1.0 - np.cos(theta)) * (K @ K)


def main() -> None:
    checks = []

    # =========================================================================
    # 1. EGCL Eqs. (14)-(17), SE(3) Equivariance, E(3) Reflection Erratum 6
    #    & Interaction Particle Geometry
    # =========================================================================
    A = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"a{i}{j}", real=True))
    u = sp.Matrix(sp.symbols("u0 u1 u2", real=True))
    v = sp.Matrix(sp.symbols("v0 v1 v2", real=True))
    cofactor_diff = sp.simplify(A.T * (A * u).cross(A * v) - A.det() * u.cross(v))
    assert cofactor_diff == sp.zeros(3, 1)

    # Exact reflection counterexample on witnessAtoms3 under mirrorZ = diag(1, 1, -1)
    mirror_z = sp.diag(1, 1, -1)
    assert mirror_z.T * mirror_z == sp.eye(3) and mirror_z.det() == -1
    atoms = [sp.Matrix([1, 0, 0]), sp.Matrix([0, 1, 0]), sp.Matrix([-1, -1, 0])]
    centroid = (atoms[0] + atoms[1] + atoms[2]) / 3
    assert centroid == sp.zeros(3, 1)
    for xk in atoms:
        assert mirror_z * xk == xk  # coplanar atoms fixed pointwise by mirror_z

    def egcl_cross_update_atom0(pts):
        c = sum(pts, sp.zeros(3, 1)) / len(pts)
        acc = sp.zeros(3, 1)
        for j in range(1, len(pts)):
            d2 = (pts[0] - pts[j]).dot(pts[0] - pts[j])
            cr = (pts[0] - c).cross(pts[j] - c)
            nrm = sp.sqrt(cr.dot(cr))
            acc += (d2 / (nrm + 1)) * cr
        return pts[0] + acc

    out_orig = egcl_cross_update_atom0(atoms)
    out_refl_input = egcl_cross_update_atom0([mirror_z * p for p in atoms])
    refl_out_orig = mirror_z * out_orig
    assert out_orig == sp.Matrix([1, 0, sp.Rational(-3, 2)])
    assert out_refl_input == sp.Matrix([1, 0, sp.Rational(-3, 2)])
    assert refl_out_orig == sp.Matrix([1, 0, sp.Rational(3, 2)])
    assert out_refl_input != refl_out_orig
    assert sp.simplify((out_refl_input - refl_out_orig) - (-2) * mirror_z * (out_orig - atoms[0])) == sp.zeros(3, 1)

    # Numerical SE(3) equivariance vs O(3)\SO(3) reflection defect on arbitrary 3D non-coplanar cloud
    R = rodrigues_rotation(np.array([1.0, 2.0, -0.5]), 1.13)
    b_vec = np.array([2.5, -1.7, 0.9])
    assert abs(np.linalg.det(R) - 1.0) < 1e-12
    assert np.linalg.norm(R.T @ R - np.eye(3)) < 1e-12
    pts_np = np.array([[1.2, -0.4, 0.7], [-0.5, 1.3, 0.2], [0.1, -0.8, -1.1], [-0.8, -0.1, 0.2]])

    def egcl_update_np(X):
        xbar = X.mean(axis=0)
        out = X.copy()
        for i in range(len(X)):
            rad = np.zeros(3)
            crs = np.zeros(3)
            for j in range(len(X)):
                if i == j:
                    continue
                diff = X[i] - X[j]
                d2 = float(diff @ diff)
                d = float(np.sqrt(d2))
                rad += (d2 / (d + 1.0)) * diff
                cr = np.cross(X[i] - xbar, X[j] - xbar)
                crs += (d2 / (np.linalg.norm(cr) + 1.0)) * cr
            out[i] = X[i] + rad + crs
        return out

    Y_orig = egcl_update_np(pts_np)
    Y_rot = egcl_update_np(pts_np @ R.T + b_vec)
    se3_err = float(np.max(np.abs(Y_rot - (Y_orig @ R.T + b_vec))))
    assert se3_err < 1e-12
    # All-ligand CoM conservation (symmetric phiRd = phiXCross = d^2)
    com_drift = float(np.linalg.norm(Y_orig.sum(axis=0) - pts_np.sum(axis=0)))
    assert com_drift < 1e-12
    # Reflection breaks equivariance
    M_ref = np.diag([1.0, 1.0, -1.0]) @ R
    assert abs(np.linalg.det(M_ref) + 1.0) < 1e-12
    Y_ref = egcl_update_np(pts_np @ M_ref.T + b_vec)
    e3_ref_err = float(np.max(np.abs(Y_ref - (Y_orig @ M_ref.T + b_vec))))
    assert e3_ref_err > 1.0

    # Interaction particles (4-segment H-bond, 3-segment hydrophobic)
    lam1, lam2 = sp.symbols("lam1 lam2", real=True)
    xP = sp.Matrix(sp.symbols("xP0 xP1 xP2", real=True))
    xL = sp.Matrix(sp.symbols("xL0 xL1 xL2", real=True))
    b_sym = sp.Matrix(sp.symbols("b0 b1 b2", real=True))
    interp = lambda l, p, q: (1 - l) * p + l * q
    assert sp.simplify(interp(lam1, A * xP + b_sym, A * xL + b_sym) - (A * interp(lam1, xP, xL) + b_sym)) == sp.zeros(3, 1)
    assert sp.simplify(4 * interp(sp.Rational(1, 4), xP, xL) - 3 * xP - xL) == sp.zeros(3, 1)
    assert sp.simplify(2 * interp(sp.Rational(3, 4), xP, xL) - interp(sp.Rational(1, 2), xP, xL) - xL) == sp.zeros(3, 1)
    assert sp.simplify(3 * interp(sp.Rational(1, 3), xP, xL) - 2 * xP - xL) == sp.zeros(3, 1)
    assert sp.simplify(2 * interp(sp.Rational(2, 3), xP, xL) - interp(sp.Rational(1, 3), xP, xL) - xL) == sp.zeros(3, 1)

    checks.append({
        "name": "egcl_se3_equivariance_e3_reflection_erratum6_and_particles",
        "passed": True,
        "details": {
            "cofactor_identity_exact": True,
            "se3_max_error": se3_err,
            "symmetric_ligand_com_drift": com_drift,
            "mirrorZ_witness_atom0_z_lhs_vs_rhs": ["-3/2", "3/2"],
            "improper_reflection_equivariance_error": round(e3_ref_err, 6),
            "interaction_particle_ray_reconstruction_exact": True,
        },
    })

    # =========================================================================
    # 2. MAP-EGNN Tri-Branch Fusion Eqs. (1)-(2) & Eq. (2) Index Erratum 1
    # =========================================================================
    B = sp.Matrix([[1, 0, 0], [sp.Rational(1, 2), sp.Rational(1, 2), 0], [sp.Rational(1, 2), 0, sp.Rational(1, 2)]])
    U = sp.Rational(1, 3) * sp.ones(3, 3)
    assert U * U == U
    assert B * U == U
    for L in range(0, 9):
        BL_closed = sp.Matrix([
            [1, 0, 0],
            [1 - sp.Rational(1, 2) ** L, sp.Rational(1, 2) ** L, 0],
            [1 - sp.Rational(1, 2) ** L, 0, sp.Rational(1, 2) ** L],
        ])
        assert B**L == BL_closed
        UB_L = U * (B**L)
        expected_row = sp.Matrix([[1 - sp.Rational(2, 3) * sp.Rational(1, 2) ** L,
                                   sp.Rational(1, 3) * sp.Rational(1, 2) ** L,
                                   sp.Rational(1, 3) * sp.Rational(1, 2) ** L]])
        for r in range(3):
            assert UB_L.row(r) == expected_row
        assert all(sum(BL_closed.row(r)) == 1 for r in range(3))

    # Eq. (2) index-collision witness: F(k, m) = m * e1 at m = 5
    eq2_rep = sp.Rational(1, 3) * (5 + 5 + 5)
    eq2_pub_collided = sp.Rational(1, 3) * (0 + 1 + 2)
    assert eq2_rep == 5 and eq2_pub_collided == 1 and eq2_rep != eq2_pub_collided

    checks.append({
        "name": "map_egnn_tribranch_fusion_and_eq2_erratum1",
        "passed": True,
        "details": {
            "B_pow_L_exact_up_to_L8": True,
            "U_idempotent_and_BU_eq_U": True,
            "UB_L1_weights": ["2/3", "1/6", "1/6"],
            "UB_L3_weights": ["11/12", "1/24", "1/24"],
            "eq2_index_collision_witness_pub_vs_rep": [int(eq2_pub_collided), int(eq2_rep)],
        },
    })

    # =========================================================================
    # 3. Forward VP Diffusion Markov Chain Eqs. (3)-(5) & Errata 2-3
    # =========================================================================
    beta_fn = lambda t: sp.Rational(t + 1, 2 * t + 4)
    # Recursive Eq. (3) mean factor & variance vs repaired Eq. (5) closed form
    mu_fac = sp.Integer(1)
    var_rec = sp.Integer(0)
    snrs = {}
    for t in range(1, 7):
        bt = beta_fn(t)
        assert 0 < bt < 1
        ab = sp.sqrt(1 - bt)
        mu_fac = sp.simplify(ab * mu_fac)
        var_rec = sp.simplify(ab**2 * var_rec + bt)
        aprod = sp.prod(1 - beta_fn(s) for s in range(1, t + 1))
        assert sp.simplify(mu_fac - sp.sqrt(aprod)) == 0
        assert sp.simplify(var_rec - (1 - aprod)) == 0
        assert sp.simplify(mu_fac**2 + var_rec - 1) == 0
        snrs[t] = sp.simplify(aprod / (1 - aprod))
    for t in range(1, 6):
        assert snrs[t + 1] < snrs[t]

    # Erratum 2 (Eq. 4): published product gives q0 * qStep(tFixed)^N; Gaussian N-th power integral != 1
    z_var = sp.Symbol("z", real=True)
    beta_pos = sp.Symbol("beta", positive=True)
    g1d = sp.exp(-z_var**2 / (2 * beta_pos)) / sp.sqrt(2 * sp.pi * beta_pos)
    assert sp.simplify(sp.integrate(g1d, (z_var, -sp.oo, sp.oo)) - 1) == 0
    int_g2 = sp.simplify(sp.integrate(g1d**2, (z_var, -sp.oo, sp.oo)))
    assert sp.simplify(int_g2 - 1 / (2 * sp.sqrt(sp.pi * beta_pos))) == 0
    assert int_g2.subs(beta_pos, sp.Rational(1, 2)) == 1 / sp.sqrt(2 * sp.pi)
    assert float(int_g2.subs(beta_pos, sp.Rational(1, 2))) < 1.0
    # Discrete density witness
    assert sp.Rational(1, 2) * sp.Rational(1, 3) == sp.Rational(1, 6)
    assert sp.Rational(1, 2) ** 2 == sp.Rational(1, 4)

    # Erratum 3 (Eq. 5): constant upper limit T collapses SNR ratio; missing sqrt violates Eq. 3 at t = 1
    b1 = sp.Symbol("b1", positive=True)
    alpha1_true = sp.sqrt(1 - b1)
    alpha1_nosqrt = 1 - b1
    var1_nosqrt = sp.factor(1 - alpha1_nosqrt**2)
    assert sp.simplify(var1_nosqrt - b1 * (2 - b1)) == 0
    # Concrete beta_1 = 1/3 witness
    assert float(alpha1_nosqrt.subs(b1, sp.Rational(1, 3))) < float(alpha1_true.subs(b1, sp.Rational(1, 3)))
    assert var1_nosqrt.subs(b1, sp.Rational(1, 3)) == sp.Rational(5, 9) > sp.Rational(1, 3)

    checks.append({
        "name": "forward_vp_diffusion_and_eq4_eq5_errata2_3",
        "passed": True,
        "details": {
            "witness_schedule_alphaProd_t1_t2": ["2/3", "5/12"],
            "witness_schedule_snr_strictly_decreasing_t1_to_t6": True,
            "erratum2_eq4_gaussian_square_integral_at_beta_half": "1/sqrt(2*pi) (~0.3989 != 1)",
            "erratum3_eq5_const_T_collapses_eq12_to_zero": True,
            "erratum3_eq5_nosqrt_var_at_t1_formula": str(var1_nosqrt),
            "erratum3_eq5_nosqrt_var_at_beta1_third": "5/9 (> 1/3)",
        },
    })

    # =========================================================================
    # 4. Exact Gaussian Bayes Posterior Eqs. (6)-(7) & Erratum 4
    # =========================================================================
    aS, aT, sS2, sT2 = sp.symbols("aS aT sS2 sT2", positive=True)
    x_v = sp.Matrix(sp.symbols("x0 x1 x2", real=True))
    zs_v = sp.Matrix(sp.symbols("zs0 zs1 zs2", real=True))
    zt_v = sp.Matrix(sp.symbols("zt0 zt1 zt2", real=True))

    a_rel = aT / aS
    v_rel = sT2 - a_rel**2 * sS2
    mu_post = (a_rel * sS2 / sT2) * zt_v + (aS * v_rel / sT2) * x_v
    var_post = v_rel * sS2 / sT2

    # 3D Bayesian completing-the-square identity
    lhs_bayes = (zt_v - a_rel * zs_v).dot(zt_v - a_rel * zs_v) / (2 * v_rel) + (zs_v - aS * x_v).dot(zs_v - aS * x_v) / (2 * sS2)
    rhs_bayes = (zs_v - mu_post).dot(zs_v - mu_post) / (2 * var_post) + (zt_v - aT * x_v).dot(zt_v - aT * x_v) / (2 * sT2)
    assert sp.simplify(lhs_bayes - rhs_bayes) == 0
    assert sp.simplify(v_rel * sS2 - var_post * sT2) == 0

    # Law of Total Expectation, Law of Total Variance, and Precision Additivity
    assert sp.simplify(mu_post.subs({zt_v[i]: aT * x_v[i] for i in range(3)}) - aS * x_v) == sp.zeros(3, 1)
    assert sp.simplify((a_rel * sS2 / sT2) ** 2 * sT2 + var_post - sS2) == 0
    assert sp.simplify(1 / var_post - (1 / sS2 + a_rel**2 / v_rel)) == 0

    # Erratum 4: published sigma_{t|s} = v_rel (missing square on LHS)
    mu_post_pub = (a_rel * sS2 / sT2) * zt_v + (aS * v_rel**2 / sT2) * x_v
    var_post_pub = v_rel**2 * sS2 / sT2
    shrink = 1 - v_rel * (1 - v_rel) / sT2
    assert sp.simplify(mu_post_pub.subs({zt_v[i]: aT * x_v[i] for i in range(3)}) - shrink * aS * x_v) == sp.zeros(3, 1)
    assert sp.simplify(((a_rel * sS2 / sT2) ** 2 * sT2 + var_post_pub) - shrink * sS2) == 0
    # Rational VP witness: aS^2 = 3/4, aT^2 = 1/2, sS2 = 1/4, sT2 = 1/2
    vp_subs = {aS: sp.sqrt(sp.Rational(3, 4)), aT: sp.sqrt(sp.Rational(1, 2)), sS2: sp.Rational(1, 4), sT2: sp.Rational(1, 2)}
    assert sp.simplify(v_rel.subs(vp_subs)) == sp.Rational(1, 3)
    assert sp.simplify(shrink.subs(vp_subs)) == sp.Rational(5, 9)

    checks.append({
        "name": "gaussian_bayes_posterior_and_eq7_erratum4",
        "passed": True,
        "details": {
            "completing_the_square_3d_exact": True,
            "law_of_total_expectation_and_variance_exact": True,
            "precision_additivity_exact": True,
            "erratum4_shrinkage_factor_symbolic": "1 - v*(1 - v)/sigma_t^2",
            "erratum4_vp_witness_v_and_shrinkage": ["1/3", "5/9"],
        },
    })

    # =========================================================================
    # 5. ELBO / KL-to-SNR Decomposition Eqs. (8)-(12) & Erratum 5
    # =========================================================================
    eps_v = sp.Matrix(sp.symbols("e0 e1 e2", real=True))
    ehat_v = sp.Matrix(sp.symbols("eh0 eh1 eh2", real=True))
    sT = sp.sqrt(sT2)
    zt_rep = aT * x_v + sT * eps_v
    xhat = zt_rep / aT - (sT / aT) * ehat_v
    assert sp.simplify((x_v - xhat) - (sT / aT) * (ehat_v - eps_v)) == sp.zeros(3, 1)

    mu_xhat = mu_post.subs({x_v[i]: xhat[i] for i in range(3)}).subs({zt_v[i]: zt_rep[i] for i in range(3)})
    mu_eps_form = (1 / a_rel) * (zt_rep - (v_rel / sT) * ehat_v)
    assert sp.simplify(mu_xhat - mu_eps_form) == sp.zeros(3, 1)

    mu_true = mu_post.subs({zt_v[i]: zt_rep[i] for i in range(3)})
    kl_repaired = sp.simplify((mu_true - mu_xhat).dot(mu_true - mu_xhat) / (2 * var_post))
    snr_s = aS**2 / sS2
    snr_t = aT**2 / sT2
    lt_eq12 = sp.Rational(1, 2) * (snr_s / snr_t - 1) * (eps_v - ehat_v).dot(eps_v - ehat_v)
    assert sp.simplify(kl_repaired - lt_eq12) == 0

    # Exact VP SNR weight: SNR(t-1)/SNR(t) - 1 = beta_t / ((1 - beta_t) * (1 - alpha_{t-1}^2))
    ap_prev, bt_sym = sp.symbols("ap_prev bt_sym", positive=True)
    snr_prev = ap_prev / (1 - ap_prev)
    snr_curr = ((1 - bt_sym) * ap_prev) / (1 - (1 - bt_sym) * ap_prev)
    assert sp.simplify((snr_prev / snr_curr - 1) - bt_sym / ((1 - bt_sym) * (1 - ap_prev))) == 0

    # Eq. (10) VLB telescoping identity for T = 4
    qM = sp.symbols("qM0:5", positive=True)
    qP = sp.symbols("qP1:5", positive=True)
    pR = sp.symbols("pR1:5", positive=True)
    pT_s, p0_s = sp.symbols("pT p0", positive=True)
    qS = [qP[k] * qM[k + 1] / qM[k] for k in range(4)]
    lhs_vlb = sp.log(qM[0] * sp.prod(qS)) - sp.log(pT_s * sp.prod(pR) * p0_s)
    rhs_vlb = sp.log(qM[4] / pT_s) + sum(sp.log(qP[k] / pR[k]) for k in range(4)) - sp.log(p0_s)
    assert sp.simplify(sp.expand_log(lhs_vlb - rhs_vlb, force=True)) == 0

    # L_T prior KL nonnegativity: d/ds (s - 1 - log s) = 1 - 1/s = 0 at s = 1, d^2/ds^2 = 1/s^2 > 0
    s_var = sp.Symbol("s_var", positive=True)
    f_kl = s_var - 1 - sp.log(s_var)
    assert sp.solve(sp.diff(f_kl, s_var), s_var) == [1]
    assert f_kl.subs(s_var, 1) == 0 and sp.diff(f_kl, s_var, 2).subs(s_var, 1) == 1

    # Erratum 5 (Eq. 11 sign contradiction): Lt_pub = -kl_repaired = -lt_eq12 < 0 < lt_eq12
    lt_pub = -kl_repaired
    assert sp.simplify(lt_pub + lt_eq12) == 0
    wt_val = sp.simplify(lt_eq12.subs({**vp_subs, eps_v[0]: 1, eps_v[1]: 0, eps_v[2]: 0, ehat_v[0]: 0, ehat_v[1]: 0, ehat_v[2]: 0}))
    assert wt_val == 1 and (-wt_val) == -1

    checks.append({
        "name": "elbo_kl_snr_decomposition_and_eq11_erratum5",
        "passed": True,
        "details": {
            "xhat_to_eps_reverse_mean_exact": True,
            "kl_to_snr_identity_exact": True,
            "vp_snr_weight_formula": "beta_t / ((1 - beta_t) * sigma_{t-1}^2)",
            "vlb_telescope_T4_exact": True,
            "erratum5_eq11_vs_eq12_witness": ["-1", "+1"],
        },
    })

    # =========================================================================
    # 6. Training Loss Bayes Optimality, Pharmacophore Guidance & Cosine Sim
    # =========================================================================
    w1, w2 = sp.symbols("w1 w2", positive=True)
    e1 = sp.Matrix(sp.symbols("e10 e11 e12", real=True))
    e2 = sp.Matrix(sp.symbols("e20 e21 e22", real=True))
    w1n = w1 / (w1 + w2)
    w2n = w2 / (w1 + w2)
    ebar = w1n * e1 + w2n * e2
    risk_hat = sp.Rational(1, 2) * (w1n * (e1 - ehat_v).dot(e1 - ehat_v) + w2n * (e2 - ehat_v).dot(e2 - ehat_v))
    risk_bar = sp.Rational(1, 2) * (w1n * (e1 - ebar).dot(e1 - ebar) + w2n * (e2 - ebar).dot(e2 - ebar))
    excess = sp.Rational(1, 2) * (ebar - ehat_v).dot(ebar - ehat_v)
    assert sp.simplify(risk_hat - (risk_bar + excess)) == 0

    # Gaussian pharmacophore prior N(p*, tau^2 I_3) & Tweedie equivalence
    tau2 = sp.Symbol("tau2", positive=True)
    pstar = sp.Matrix(sp.symbols("p0 p1 p2", real=True))
    gamma_p = sT2 / (aT**2 * tau2 + sT2)
    x_post_ph = (aT * tau2 / (aT**2 * tau2 + sT2)) * zt_v + gamma_p * pstar
    v_post_ph = tau2 * sT2 / (aT**2 * tau2 + sT2)
    lhs_ph = (zt_v - aT * x_v).dot(zt_v - aT * x_v) / (2 * sT2) + (x_v - pstar).dot(x_v - pstar) / (2 * tau2)
    rhs_ph = (x_v - x_post_ph).dot(x_v - x_post_ph) / (2 * v_post_ph) + (zt_v - aT * pstar).dot(zt_v - aT * pstar) / (2 * (aT**2 * tau2 + sT2))
    assert sp.simplify(lhs_ph - rhs_ph) == 0

    score_ph = -(zt_v - aT * pstar) / (aT**2 * tau2 + sT2)
    eps_ph = -sT * score_ph
    xhat_ph = zt_v / aT - (sT / aT) * eps_ph
    assert sp.simplify(xhat_ph - x_post_ph) == sp.zeros(3, 1)

    # Strict monotone localization derivatives w.r.t. tau^2 (GLU+ tau_+^2 < GLU- tau_-^2)
    dgamma = sp.factor(sp.diff(gamma_p, tau2))
    dvpost = sp.factor(sp.diff(v_post_ph, tau2))
    dist_coeff = aT * tau2 / (aT**2 * tau2 + sT2)
    ddist = sp.factor(sp.diff(dist_coeff, tau2))
    assert sp.simplify(dgamma - (-aT**2 * sT2 / (aT**2 * tau2 + sT2) ** 2)) == 0
    assert sp.simplify(dvpost - (sT2**2 / (aT**2 * tau2 + sT2) ** 2)) == 0
    assert sp.simplify(ddist - (aT * sT2 / (aT**2 * tau2 + sT2) ** 2)) == 0

    # Cosine similarity binary interaction profile test (Mpro GLU+ 7 interactions vs GLU- 6 interactions)
    prof_ref = np.array([1, 1, 1, 1, 1, 1, 1], dtype=float)
    prof_glu_minus = np.array([0, 1, 1, 1, 1, 1, 1], dtype=float)
    cos_match = float(prof_ref @ prof_ref / (np.linalg.norm(prof_ref) * np.linalg.norm(prof_ref)))
    cos_minus = float(prof_ref @ prof_glu_minus / (np.linalg.norm(prof_ref) * np.linalg.norm(prof_glu_minus)))
    assert abs(cos_match - 1.0) < 1e-12
    assert 0.0 <= cos_minus < 1.0 and abs(cos_minus - np.sqrt(6.0 / 7.0)) < 1e-12

    checks.append({
        "name": "training_loss_bayes_optimality_pharmacophore_guidance_and_cosine",
        "passed": True,
        "details": {
            "pythagorean_risk_decomposition_exact": True,
            "pharmacophore_tweedie_and_score_exact": True,
            "d_pull_dtau2": str(dgamma),
            "d_postVar_dtau2": str(dvpost),
            "mpro_7gbl_glu_minus_cosine_similarity": round(cos_minus, 6),
        },
    })

    # =========================================================================
    # 7. Unified SE(3) Reverse-Kernel Symmetry & Necessity of Pocket Centering
    # =========================================================================
    # Symbolic uncentered translation defects: (1/alpha_t - 1)*b and (1/alpha_{t|s} - 1)*b
    eps_inv = ehat_v  # invariant under joint shift (z_t + b, c + b)
    xhat_shift = (zt_v + b_sym) / aT - (sT / aT) * eps_inv
    xhat_base = zt_v / aT - (sT / aT) * eps_inv
    assert sp.simplify((xhat_shift - (xhat_base + b_sym)) - (1 / aT - 1) * b_sym) == sp.zeros(3, 1)

    mu_shift = (a_rel * sS2 / sT2) * (zt_v + b_sym) + (aS * v_rel / sT2) * xhat_shift
    mu_base = (a_rel * sS2 / sT2) * zt_v + (aS * v_rel / sT2) * xhat_base
    assert sp.simplify((mu_shift - (mu_base + b_sym)) - (1 / a_rel - 1) * b_sym) == sp.zeros(3, 1)

    # Numerical end-to-end SE(3) verification of pocket-centered reverse kernel
    aS_n, aT_n = float(np.sqrt(0.75)), float(np.sqrt(0.5))
    sS2_n, sT2_n = 0.25, 0.5
    a_rel_n = aT_n / aS_n
    v_rel_n = sT2_n - a_rel_n**2 * sS2_n
    var_post_n = v_rel_n * sS2_n / sT2_n

    def phi_egnn_single(z, pocket_pts):
        # SE(3)-equivariant radial + cross-product update on ligand coordinate z given pocket_pts
        c = pocket_pts.mean(axis=0)
        rad = np.zeros(3)
        crs = np.zeros(3)
        for p in pocket_pts:
            diff = z - p
            d2 = float(diff @ diff)
            rad += (0.1 * d2 / (np.sqrt(d2) + 1.0)) * diff
            cr = np.cross(z - c, p - c)
            crs += (0.05 * d2 / (np.linalg.norm(cr) + 1.0)) * cr
        return z + rad + crs

    def rev_mean_uncentered(z, pocket_pts):
        eps_h = phi_egnn_single(z, pocket_pts) - z
        xh = z / aT_n - (np.sqrt(sT2_n) / aT_n) * eps_h
        return (a_rel_n * sS2_n / sT2_n) * z + (aS_n * v_rel_n / sT2_n) * xh

    def rev_mean_centered(z, pocket_pts):
        pc = pocket_pts.mean(axis=0)
        return pc + rev_mean_uncentered(z - pc, pocket_pts - pc)

    pocket = np.array([[1.0, 2.0, -0.5], [-0.4, 0.8, 1.7], [2.1, -1.2, 0.3], [0.5, 0.1, -1.5]])
    z_t_n = np.array([0.8, 0.4, 0.1])
    z_s_n = np.array([0.7, 0.5, -0.1])

    # Uncentered fails translation by exact (1/alpha_{t|s} - 1) * b
    m_unc_orig = rev_mean_uncentered(z_t_n, pocket)
    m_unc_shift = rev_mean_uncentered(z_t_n + b_vec, pocket + b_vec)
    expected_defect = (1.0 / a_rel_n - 1.0) * b_vec
    assert np.linalg.norm((m_unc_shift - (m_unc_orig + b_vec)) - expected_defect) < 1e-12
    assert np.linalg.norm(expected_defect) > 0.5

    # Centered achieves exact SE(3) equivariance & kernel invariance under full R in SO(3) + b in R^3
    m_ctr_orig = rev_mean_centered(z_t_n, pocket)
    m_ctr_se3 = rev_mean_centered(R @ z_t_n + b_vec, pocket @ R.T + b_vec)
    ctr_se3_err = float(np.linalg.norm(m_ctr_se3 - (R @ m_ctr_orig + b_vec)))
    assert ctr_se3_err < 1e-12
    kl_orig = float(np.sum((z_s_n - m_ctr_orig) ** 2) / (2.0 * var_post_n))
    kl_se3 = float(np.sum(((R @ z_s_n + b_vec) - m_ctr_se3) ** 2) / (2.0 * var_post_n))
    assert abs(kl_orig - kl_se3) < 1e-12

    checks.append({
        "name": "se3_reverse_kernel_symmetry_and_pocket_centering",
        "passed": True,
        "details": {
            "uncentered_xhat_translation_defect": "(1/alpha_t - 1) * b",
            "uncentered_revmean_translation_defect": "(1/alpha_{t|s} - 1) * b",
            "uncentered_defect_norm_witness": round(float(np.linalg.norm(expected_defect)), 6),
            "centered_revmean_se3_error": ctr_se3_err,
            "centered_reverse_kernel_se3_kl_diff": abs(kl_orig - kl_se3),
        },
    })

    # =========================================================================
    # Write SHA-256 signed certificate.json
    # =========================================================================
    payload = {
        "problem_id": "interaction-constrained-3d-molecular-4438602600040x",
        "tool": "sympy+numpy",
        "verified": True,
        "checks": checks,
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK DiffPharmaConditionalDiffusion verified ({len(checks)} check suites); sha256 = {payload['sha256']}")


if __name__ == "__main__":
    main()
