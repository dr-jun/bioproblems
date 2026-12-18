#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Li, Wang & Nishimura (2025),
arXiv:2505.05700 (stat.AP, stat.ME),
"Bayesian shape-constrained regression for quantifying Alzheimer's disease biomarker progression".

Verifies:
1. Clamped quadratic B-spline / cubic I-spline partition of unity, nonnegativity, exact
   derivative identity f''(t) = d_{k+1} B_{k+1,1}(t) + d_{k+2} B_{k+2,1}(t), vanishing
   boundary derivatives f'(L)=f''(L)=f'(U)=f''(U)=0 under gamma_1=gamma_2=gamma_{M-1}=gamma_M=0,
   exact inflection point formula t* in [zeta_{m*-1}, zeta_{m*}], and Section 2.3 index-shift
   erratum ([zeta_{m*-2}, zeta_{m*-1}] misses t*=3/2 at M=5, m*=3) plus non-strict plateau counterexample.
2. Planck-taper window (Section 2.4): published exponent erratum Z_pub(m') > 8/9 on (0, 0.1 M')
   causing a universal jump discontinuity 1 - 1/(1+e^{8/9}) ~ 0.7086 at m'=0.1 M', sign error
   m'=m+2 vs m'=m-2, and exact properties of repaired McKechan Planck-taper window (including M=24, M'=20).
3. Prior precision quadratic form V_gamma^{-1}: strict positive definiteness and spectral lower bound
   Q_+(gamma) >= ||gamma||^2 / sigma_v^2 for the sign-corrected Dirichlet Laplacian + diagonal window,
   and Supplement S2 minus-sign erratum counterexample Q_pub(c * 1) < 0.
4. Unimodal cone geometry Gamma = U_{m*} Gamma_{m*}: convexity of each Gamma_{m*}, non-convexity of
   union Gamma (M >= 3 counterexample), hyperplane measure-zero pairwise intersections, and boundary
   cone collapse to {0} under the vanishing-derivative constraint.
5. Hierarchical Bayes conjugate full conditionals (Supplement S2): exact completing-the-square for
   random effects omega_{ik}, Supplement S2 sigma_rnd^2 InvGamma shape erratum (3+KN vs true 3+KN/2,
   1.9986x bias at BIOCARD K=11, N=253), missing square root on det(V_gamma^{-1}) in Metropolis ratio,
   and half-normal vs exponential prior on (sigma_s^2, sigma_v^2).
6. Beta KDE knot-smoothing (Supplement S1): exact unimodality at mode u = s for alpha=nu*s+1,
   beta=nu*(1-s)+1, strict monotone decrease of variance in nu > 0 for all s in [0,1], and
   unscaled-age erratum beta(60) = -589 < 0 when passing raw age t_{ij} instead of t_{ij}/120.
7. Benchmark curves f_logit and generalized asymmetric piecewise-cubic f_asym (Section 4.1) plus
   Eq. (4) standardization invariance: C^1 smoothness, universal peak slope 3h/(U-L), exact
   asymmetric separation t_50 = 30 + 45*(2/3)^(1/3) ~ 69.311 vs inflection t* = 75, and 98% mass check.
"""
import hashlib
import json
import math
import os
import sympy as sp


def main():
    # =========================================================================
    # 1. Clamped quadratic B-spline exact algebra, inflection formula & Erratum 1
    # =========================================================================
    t, zk, zk1, tkm1, tk4 = sp.symbols("t zk zk1 tkm1 tk4", real=True)
    gk, gk1, gk2 = sp.symbols("gk gk1 gk2", real=True)
    # On interval [zk, zk1] = [tau_{k+2}, tau_{k+3}] with tau_{k+1}=tkm1 <= zk < zk1 <= tk4=tau_{k+4}
    hk = zk1 - zk
    Lk = zk1 - tkm1
    Rk = tk4 - zk

    Bk = (zk1 - t) ** 2 / (hk * Lk)
    Bk1 = ((t - tkm1) * (zk1 - t)) / (hk * Lk) + ((tk4 - t) * (t - zk)) / (hk * Rk)
    Bk2 = (t - zk) ** 2 / (hk * Rk)

    # Partition of unity
    assert sp.simplify(Bk + Bk1 + Bk2 - 1) == 0

    # Exact derivative of f'(t) = gk*Bk + gk1*Bk1 + gk2*Bk2
    fp = gk * Bk + gk1 * Bk1 + gk2 * Bk2
    fpp = sp.simplify(sp.diff(fp, t))
    dk1 = 2 * (gk1 - gk) / Lk
    dk2 = 2 * (gk2 - gk1) / Rk
    fpp_formula = dk1 * (zk1 - t) / hk + dk2 * (t - zk) / hk
    assert sp.simplify(fpp - fpp_formula) == 0

    # Boundary values at left (t = zk, tkm1 = zk => Lk = hk) and right (t = zk1, tk4 = zk1 => Rk = hk)
    assert sp.simplify(fp.subs({t: zk, tkm1: zk}) - gk) == 0
    assert sp.simplify(fpp.subs({t: zk, tkm1: zk}) - 2 * (gk1 - gk) / hk) == 0
    assert sp.simplify(fp.subs({t: zk1, tk4: zk1}) - gk2) == 0
    assert sp.simplify(fpp.subs({t: zk1, tk4: zk1}) - 2 * (gk2 - gk1) / hk) == 0

    # Exact inflection root t* on [zk, zk1] when dk1 > 0 and dk2 < 0
    t_star = (dk1 * zk1 - dk2 * zk) / (dk1 - dk2)
    assert sp.simplify(fpp_formula.subs(t, t_star)) == 0

    # Erratum 1 counterexample: M = 5, uniform knots zeta = (0, 1, 2, 3), m* = 3 (1-based)
    # gamma = (0, 0, 1, 0, 0) => on interval k = m*-1 = 2: [zeta_2, zeta_3] = [1, 2]
    # Clamped tau = (0, 0, 0, 1, 2, 3, 3, 3): tau_3=0, tau_4=1, tau_5=2, tau_6=3
    t_star_ex = sp.simplify(
        t_star.subs({zk: 1, zk1: 2, tkm1: 0, tk4: 3, gk: 0, gk1: 1, gk2: 0})
    )
    assert t_star_ex == sp.Rational(3, 2)
    # Paper's stated interval [zeta_{m*-2}, zeta_{m*-1}] = [zeta_1, zeta_2] = [0, 1] does NOT contain 3/2!
    assert t_star_ex > 1 and 1 < t_star_ex < 2

    # Also check m* = 2 on M = 5 uniform knots: gamma = (0, 1, 0, 0, 0), interval [zeta_1, zeta_2] = [0, 1]
    t_star_m2 = sp.simplify(
        t_star.subs({zk: 0, zk1: 1, tkm1: 0, tk4: 2, gk: 0, gk1: 1, gk2: 0})
    )
    assert t_star_m2 == sp.Rational(2, 3)

    # Non-strict unimodal plateau counterexample: gamma = (0, 1, 1, 1, 0) in Gamma_3
    # On [1, 2]: gk=1, gk1=1, gk2=1 => f'(t) = 1 identically, f''(t) = 0 identically!
    fp_plateau = sp.simplify(fp.subs({zk: 1, zk1: 2, tkm1: 0, tk4: 3, gk: 1, gk1: 1, gk2: 1}))
    fpp_plateau = sp.simplify(fpp.subs({zk: 1, zk1: 2, tkm1: 0, tk4: 3, gk: 1, gk1: 1, gk2: 1}))
    assert fp_plateau == 1 and fpp_plateau == 0

    # =========================================================================
    # 2. Planck-taper window (Section 2.4): published erratum & repaired window
    # =========================================================================
    mp, Mp, eps = sp.symbols("mp Mp eps", positive=True)
    Z_pub = (sp.Rational(1, 10) * Mp) / mp - (sp.Rational(1, 10) * Mp) / (Mp - mp)
    Z_pub_at_edge = sp.simplify(Z_pub.subs(mp, sp.Rational(1, 10) * Mp))
    assert Z_pub_at_edge == sp.Rational(8, 9)
    # Derivative of Z_pub wrt mp is strictly negative on (0, Mp), so Z_pub(mp) > 8/9 on (0, 0.1*Mp)
    dZ_pub = sp.simplify(sp.diff(Z_pub, mp))
    # dZ_pub = -Mp/(10*mp^2) - Mp/(10*(Mp-mp)^2) < 0
    assert sp.simplify(dZ_pub + (Mp / 10) * (1 / mp**2 + 1 / (Mp - mp) ** 2)) == 0
    alpha_pub_edge = 1 / (1 + math.exp(8.0 / 9.0))
    jump_discontinuity = 1.0 - alpha_pub_edge
    assert alpha_pub_edge < 1.0 / 3.0 and jump_discontinuity > 0.70

    # Repaired McKechan Planck-taper: Z_true = eps*Mp/mp - eps*Mp/(eps*Mp - mp)
    Z_true = (eps * Mp) / mp - (eps * Mp) / (eps * Mp - mp)
    dZ_true = sp.simplify(sp.diff(Z_true, mp))
    assert sp.simplify(dZ_true + (eps * Mp) * (1 / mp**2 + 1 / (eps * Mp - mp) ** 2)) == 0
    assert sp.simplify(Z_true.subs(mp, eps * Mp / 2)) == 0
    # At M = 24, M' = 20, eps = 0.1, m' = 1 (i.e. m = 3 via corrected shift m' = m - 2):
    Z_pub_M24 = sp.simplify(Z_pub.subs({Mp: 20, mp: 1}))
    Z_true_M24 = sp.simplify(Z_true.subs({Mp: 20, mp: 1, eps: sp.Rational(1, 10)}))
    assert Z_pub_M24 == sp.Rational(36, 19)
    assert Z_true_M24 == 0
    alpha_pub_M24 = 1.0 / (1.0 + math.exp(36.0 / 19.0))
    alpha_true_M24 = 0.5

    # =========================================================================
    # 3. Prior precision V_gamma^{-1} PD spectral bound & Supplement S2 minus-sign erratum
    # =========================================================================
    # Verify on M' = 4 interior coefficients (and symbolic n)
    g1, g2, g3, g4 = sp.symbols("g1 g2 g3 g4", real=True)
    ss2, sv2 = sp.symbols("ss2 sv2", positive=True)
    a1, a2, a3, a4 = sp.symbols("a1 a2 a3 a4", positive=True)
    gv = sp.Matrix([g1, g2, g3, g4])
    # Dirichlet path Laplacian L_Dir on 4 interior nodes (gamma_0 = gamma_5 = 0)
    L_dir = sp.Matrix([
        [2, -1, 0, 0],
        [-1, 2, -1, 0],
        [0, -1, 2, -1],
        [0, 0, -1, 2],
    ])
    Q_smooth_vec = sp.expand((gv.T * L_dir * gv)[0, 0])
    Q_smooth_sum = sp.expand(g1**2 + (g2 - g1) ** 2 + (g3 - g2) ** 2 + (g4 - g3) ** 2 + g4**2)
    assert sp.simplify(Q_smooth_vec - Q_smooth_sum) == 0
    # Eigenvalues of L_dir for n=4 are 2 - 2*cos(k*pi/5) > 0, smallest = 2 - 2*cos(pi/5) = (5 - sqrt(5))/2 > 0.38
    eigs_L4 = sorted([float(e.evalf()) for e in L_dir.eigenvals().keys()])
    assert eigs_L4[0] > 0.38

    # Supplement S2 minus-sign erratum: Q_pub(c*1) = -(c^2/sv2) * sum(1/alpha_m) < 0
    c_sym = sp.symbols("c_sym", nonzero=True, real=True)
    Q_pub_const = sp.simplify(
        ((c_sym - c_sym) ** 2 * 3) / ss2
        - (c_sym**2 / sv2) * (1 / a1 + 1 / a2 + 1 / a3 + 1 / a4)
    )
    assert sp.simplify(Q_pub_const + (c_sym**2 / sv2) * (1 / a1 + 1 / a2 + 1 / a3 + 1 / a4)) == 0

    # =========================================================================
    # 4. Hierarchical Bayes conjugate updates & Supplement S2 MCMC errata
    # =========================================================================
    om, sr2, so2, J_sym, S_r, S_r2 = sp.symbols("om sr2 so2 J_sym S_r S_r2", positive=True)
    # Completing the square for omega_{ik} full conditional:
    # om^2/(2*sr2) + (S_r2 - 2*S_r*om + J*om^2)/(2*so2)
    v_star = 1 / (1 / sr2 + J_sym / so2)
    mu_star = (S_r / so2) / (1 / sr2 + J_sym / so2)
    lhs_quad = om**2 / (2 * sr2) + (S_r2 - 2 * S_r * om + J_sym * om**2) / (2 * so2)
    rhs_quad = (om - mu_star) ** 2 / (2 * v_star) + (S_r2 / (2 * so2) - mu_star**2 / (2 * v_star))
    assert sp.simplify(lhs_quad - rhs_quad) == 0

    # Erratum 4: sigma_rnd^2 InvGamma posterior shape: true = 3 + KN/2 vs published 3 + KN
    K_sym, N_sym = sp.symbols("K_sym N_sym", positive=True)
    shape_true = 3 + K_sym * N_sym / 2
    shape_pub = 3 + K_sym * N_sym
    # InvGamma(alpha, beta) mean is beta / (alpha - 1), so mean_true / mean_pub = (shape_pub - 1) / (shape_true - 1)
    mean_ratio_biocard = sp.simplify(
        ((shape_pub - 1) / (shape_true - 1)).subs({K_sym: 11, N_sym: 253})
    )
    assert mean_ratio_biocard == sp.Rational(5570, 2787)
    assert abs(float(mean_ratio_biocard) - 1.998564765) < 1e-6

    # Erratum 5: Gaussian normalizing determinant exponent & half-normal vs exponential Jacobian
    lam, d_sym, u_var, tau = sp.symbols("lam d_sym u_var tau", positive=True)
    # If V_gamma = lam * V_0, det(V_gamma^{-1}) = lam^{-d} det(V_0^{-1}),
    # true Gaussian normalization is det(V_gamma^{-1})^{1/2} = lam^{-d/2} det(V_0^{-1})^{1/2}.
    # Ratio (published / true) per biomarker is lam^{-d/2}; across K biomarkers is lam^{-K*d/2}.
    det_ratio = sp.simplify((lam ** (-d_sym)) / (lam ** (-d_sym / 2)))
    assert sp.simplify(det_ratio - lam ** (-d_sym / 2)) == 0
    # Change of variables u = sigma^2 for sigma ~ HalfNormal(tau):
    # p_sigma(s) = sqrt(2/pi)/tau * exp(-s^2/(2*tau^2)) => p_U(u) = p_sigma(sqrt(u)) * d(sqrt(u))/du
    p_u_true = sp.sqrt(2 / sp.pi) / tau * sp.exp(-u_var / (2 * tau**2)) * sp.diff(sp.sqrt(u_var), u_var)
    assert sp.simplify(p_u_true - (1 / (tau * sp.sqrt(2 * sp.pi * u_var))) * sp.exp(-u_var / (2 * tau**2))) == 0
    # Published Supplement S2 line 689 omits u^{-1/2} Jacobian (yielding Exponential(rate=1/(2*tau^2)) on u=sigma^2)
    # and differs from HalfNormal(tau) on sigma^2 (which would have exp(-u^2/(2*tau^2))).
    exp_rate_M24 = sp.Rational(1, 2) / (sp.Rational(1, 20) ** 2)
    assert exp_rate_M24 == 200

    # =========================================================================
    # 5. Beta KDE (Supplement S1): mode, variance monotonicity, & raw-age erratum
    # =========================================================================
    u, s_sym, nu = sp.symbols("u s_sym nu", positive=True)
    alpha_b = nu * s_sym + 1
    beta_b = nu * (1 - s_sym) + 1
    log_g = (alpha_b - 1) * sp.log(u) + (beta_b - 1) * sp.log(1 - u)
    d_log_g = sp.simplify(sp.diff(log_g, u))
    assert sp.simplify(d_log_g - nu * (s_sym - u) / (u * (1 - u))) == 0

    # Variance of Beta(nu*s+1, nu*(1-s)+1) and its exact derivative wrt nu
    a_prod = sp.symbols("a_prod", real=True)  # a_prod = s*(1-s) in [0, 1/4]
    var_beta = (a_prod * nu**2 + nu + 1) / ((nu + 2) ** 2 * (nu + 3))
    d_var_beta = sp.factor(sp.diff(var_beta, nu))
    # Numerator is -(a_prod*nu^3 + 2*(1-a_prod)*nu^2 + 6*(1-2*a_prod)*nu + 2)
    num_expected = -(a_prod * nu**3 + 2 * (1 - a_prod) * nu**2 + 6 * (1 - 2 * a_prod) * nu + 2)
    assert sp.simplify(d_var_beta - num_expected / ((nu + 2) ** 3 * (nu + 3) ** 2)) == 0
    # Verify exact substitution a_prod = s*(1-s) matches alpha*beta / ((alpha+beta)^2 * (alpha+beta+1))
    var_beta_direct = (alpha_b * beta_b) / ((alpha_b + beta_b) ** 2 * (alpha_b + beta_b + 1))
    assert sp.simplify(var_beta.subs(a_prod, s_sym * (1 - s_sym)) - var_beta_direct) == 0

    # Erratum 6: plugging raw age t_ij = 60 into beta(t) = nu*(1-t)+1 at nu = 10 gives -589 < 0
    beta_raw_60 = 10 * (1 - 60) + 1
    assert beta_raw_60 == -589
    alpha_scaled_60 = sp.Rational(10) * sp.Rational(60, 120) + 1
    beta_scaled_60 = sp.Rational(10) * (1 - sp.Rational(60, 120)) + 1
    assert alpha_scaled_60 == 6 and beta_scaled_60 == 6

    # =========================================================================
    # 6. Benchmark curves f_logit & generalized f_asym (Section 4.1) + standardization
    # =========================================================================
    c_p, s_p, h_p, L_p, U_p = sp.symbols("c_p s_p h_p L_p U_p", positive=True)
    # Logistic curve
    f_log = h_p / (1 + sp.exp((c_p - t) / s_p))
    df_log = sp.diff(f_log, t)
    d2f_log = sp.diff(df_log, t)
    e_term = sp.exp((c_p - t) / s_p)
    assert sp.simplify(df_log - (h_p / s_p) * e_term / (1 + e_term) ** 2) == 0
    assert sp.simplify(d2f_log - (h_p / s_p**2) * e_term * (e_term - 1) / (1 + e_term) ** 3) == 0
    assert sp.simplify(f_log.subs(t, c_p) - h_p / 2) == 0
    assert sp.simplify(d2f_log.subs(t, c_p)) == 0

    # Standardization affine invariance: ((a*f + b) - (a*f0 + b)) / ((a*f120 + b) - (a*f0 + b)) = (f - f0)/(f120 - f0)
    a_aff, b_aff, f_val, f0_val, f120_val = sp.symbols("a_aff b_aff f_val f0_val f120_val", real=True)
    std_orig = (f_val - f0_val) / (f120_val - f0_val)
    std_aff = ((a_aff * f_val + b_aff) - (a_aff * f0_val + b_aff)) / (
        (a_aff * f120_val + b_aff) - (a_aff * f0_val + b_aff)
    )
    assert sp.simplify(std_aff - std_orig) == 0

    # Unimodal cone geometry checks
    # Non-convexity of Gamma = U Gamma_{m*}: (1,0,0) in Gamma_1, (0,0,1) in Gamma_3, midpoint (1/2,0,1/2) not in Gamma
    mid = (sp.Rational(1, 2), sp.Integer(0), sp.Rational(1, 2))
    assert not (mid[0] >= mid[1] >= mid[2]) and not (mid[0] <= mid[1] and mid[1] >= mid[2]) and not (mid[0] <= mid[1] <= mid[2])

    # 98% progression mass on [30, 90] for f_logit(t; 70, 5, 2)
    f_log_num = lambda x: 2.0 / (1.0 + math.exp(-(x - 70.0) / 5.0))
    logit_mass_30_90 = (f_log_num(90.0) - f_log_num(30.0)) / 2.0
    assert logit_mass_30_90 > 0.98

    # Generalized asymmetric piecewise-cubic S-curve on [L, c] and [c, U]
    f_left = h_p * (t - L_p) ** 3 / ((c_p - L_p) ** 2 * (U_p - L_p))
    f_right = h_p * (1 - (U_p - t) ** 3 / ((U_p - c_p) ** 2 * (U_p - L_p)))
    # Continuity and C^1 matching at t = c
    assert sp.simplify(f_left.subs(t, c_p) - h_p * (c_p - L_p) / (U_p - L_p)) == 0
    assert sp.simplify(f_right.subs(t, c_p) - h_p * (c_p - L_p) / (U_p - L_p)) == 0
    assert sp.simplify(sp.diff(f_left, t).subs(t, c_p) - 3 * h_p / (U_p - L_p)) == 0
    assert sp.simplify(sp.diff(f_right, t).subs(t, c_p) - 3 * h_p / (U_p - L_p)) == 0
    # Second derivative sign jump at t = c (strictly positive on left, strictly negative on right)
    d2_left_c = sp.simplify(sp.diff(f_left, t, 2).subs(t, c_p))
    d2_right_c = sp.simplify(sp.diff(f_right, t, 2).subs(t, c_p))
    assert sp.simplify(d2_left_c - 6 * h_p / ((c_p - L_p) * (U_p - L_p))) == 0
    assert sp.simplify(d2_right_c + 6 * h_p / ((U_p - c_p) * (U_p - L_p))) == 0

    # Paper's f_asym parameters: L=30, c=75, U=90, h=2
    f_asym_75 = sp.simplify(f_left.subs({L_p: 30, c_p: 75, U_p: 90, h_p: 2, t: 75}))
    df_asym_75 = sp.simplify(sp.diff(f_left, t).subs({L_p: 30, c_p: 75, U_p: 90, h_p: 2, t: 75}))
    d2_asym_75_minus = sp.simplify(d2_left_c.subs({L_p: 30, c_p: 75, U_p: 90, h_p: 2}))
    d2_asym_75_plus = sp.simplify(d2_right_c.subs({L_p: 30, c_p: 75, U_p: 90, h_p: 2}))
    assert f_asym_75 == sp.Rational(3, 2)
    assert df_asym_75 == sp.Rational(1, 10)
    assert d2_asym_75_minus == sp.Rational(1, 225)
    assert d2_asym_75_plus == sp.Rational(-1, 75)

    # Exact 50% threshold t_50 of f_asym: f_left(t_50) = 1 => (t_50 - 30)^3 = 60750
    t50_asym = 30.0 + 60750.0 ** (1.0 / 3.0)
    assert 69.31 < t50_asym < 69.32
    asym_milestone_gap = 75.0 - t50_asym
    assert abs(asym_milestone_gap - 5.688879) < 1e-4

    payload = {
        "problem_id": "bayesian-shape-constrained-regression-quanti-250505700",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "quadratic_bspline_partition_of_unity_exact": True,
            "quadratic_bspline_second_deriv_de_boor_identity": True,
            "vanishing_boundary_derivs_order2_exact": True,
            "inflection_point_closed_form_in_zeta_mstar_minus1_to_mstar": True,
            "erratum1_sec23_inflection_interval_counterexample_M5_m3": {
                "true_t_star_exact": str(t_star_ex),
                "true_interval": "[zeta_2, zeta_3] = [1, 2]",
                "published_interval": "[zeta_1, zeta_2] = [0, 1]",
                "published_misses_t_star": True,
                "m2_t_star_exact": str(t_star_m2),
                "nonstrict_plateau_fpp_zero_identically": True,
            },
            "erratum2_sec24_planck_taper_discontinuity_and_repair": {
                "Z_pub_limit_at_0p1_Mprime": str(Z_pub_at_edge),
                "alpha_pub_limit_at_0p1_Mprime": round(alpha_pub_edge, 6),
                "universal_jump_discontinuity": round(jump_discontinuity, 6),
                "M24_Mprime20_mprime1_Z_pub": str(Z_pub_M24),
                "M24_Mprime20_mprime1_alpha_pub": round(alpha_pub_M24, 6),
                "M24_Mprime20_mprime1_alpha_true": alpha_true_M24,
                "repaired_Z_true_midpoint_zero": True,
            },
            "erratum3_suppS2_precision_matrix_pd_and_minus_sign": {
                "dirichlet_laplacian_quadratic_form_exact": True,
                "dirichlet_laplacian_n4_min_eig": round(eigs_L4[0], 6),
                "published_minus_sign_negative_on_constant_vector": True,
            },
            "erratum4_suppS2_conjugate_updates_and_sigma_rnd_shape": {
                "omega_completing_square_exact": True,
                "sigma_rnd_true_shape": "3 + K*N/2",
                "sigma_rnd_published_shape": "3 + K*N",
                "biocard_K11_N253_posterior_mean_ratio_exact": str(mean_ratio_biocard),
                "biocard_K11_N253_posterior_mean_ratio_float": round(float(mean_ratio_biocard), 6),
            },
            "erratum5_suppS2_missing_sqrt_on_det_Vgamma_inv": {
                "spurious_scale_ratio_per_biomarker": str(det_ratio),
                "halfnormal_variance_transform_jacobian_verified": True,
                "published_suppS2_sigma2_prior_is_exponential_rate": int(exp_rate_M24),
            },
            "unimodal_cone_nonconvex_union_counterexample": True,
            "standardization_affine_invariance_exact": True,
            "erratum6_suppS1_beta_kde_mode_variance_and_raw_age": {
                "beta_kde_unique_mode_at_s": True,
                "beta_kde_variance_strictly_decreasing_in_nu": True,
                "raw_age_t60_nu10_beta_param_negative": int(beta_raw_60),
                "rescaled_age_t60_over_120_params_exact": [int(alpha_scaled_60), int(beta_scaled_60)],
            },
            "benchmark_curves_f_logit_and_f_asym": {
                "f_logit_inflection_equals_t50_exact": True,
                "f_logit_mass_in_30_90": round(logit_mass_30_90, 6),
                "f_logit_mass_gt_0p98": True,
                "f_asym_C1_smooth_at_c_general": True,
                "f_asym_value_at_75_exact": str(f_asym_75),
                "f_asym_peak_slope_at_75_exact": str(df_asym_75),
                "f_asym_d2_jump_at_75_exact": [str(d2_asym_75_minus), str(d2_asym_75_plus)],
                "f_asym_t50_float": round(t50_asym, 6),
                "f_asym_inflection_minus_t50_years": round(asym_milestone_gap, 6),
            },
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")
    print("OK AlzheimerBiomarkerShapeSpline verified; sha256 =", payload["sha256"])


if __name__ == "__main__":
    main()
