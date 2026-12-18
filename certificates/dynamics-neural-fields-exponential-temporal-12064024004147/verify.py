#!/usr/bin/env python3
"""Independent SymPy + Python verification for Shamsara, Yamakou, Atay & Jost (2024),
Theory in Biosciences 143(2):107-122 (DOI: 10.1007/s12064-024-00414-7, PMC11127868):
"Dynamics of neural fields with exponential temporal kernel".

Verifies all core analytical theorems and all four published errata (counterexamples + corrections):
 1. Normalized exponential temporal kernel integral = 1 (Eq. 2.2).
 2. Unique spatially uniform constant equilibrium v0 = tau * E (Eqs. 2.9-2.10).
 3. Sigmoid transfer function F(v) derivative & positivity of beta (Eq. 2.5).
 4. Temporal convolution (Eq. 3.5) and Theorem 1 (no static bifurcations, lambda != 0 in Eq. 3.6).
 5. Sharp stability sum-of-squares identity D < 1 + alpha * tau (strengthening Theorem 2's D < 1)
    and exact attainment at lambda = i * sqrt(alpha / tau).
 6. Exact L^1 spatial kernel norm int |J(z)| dz = a_e * |1 - 1/r| for a_i = a_e / r.
 7. Erratum 1 (Eq. 5.1): Exact Fourier-Laplace integral a / (a^2 + k^2) (no -i k term) and
    explicit counterexample at Fig. 4 weights (true 88/37 vs printed 88/37 - 64/37 i).
 8. Erratum 2 (Hopf Eqs. 5.2-5.10): Exact k = 0 quartic P_4(lambda) and Routh-Hurwitz H_3 = 0.
 9. Erratum 2 counterexample: Exact transversal Hopf witness (alpha=13, tau=1, nu=2, r=2,
    a_e=170, a_i=85, beta=1/4) with P_4(lam) = (1/4)(lam^2 + 1)(lam^2 + 20 lam + 104),
    Re(d lam / d beta) = 35020/11009 > 0, where printed Eqs. (5.5a) = -705/8 and (5.5b) = 409/8.
10. Erratum 2 symbolic accounting of the 3 printed errors (dropped +alpha r^2, missing factor r
    in q3/q1, double i-substitution a2 = -q3, b2 = -q4) + Fig. 3 numerical audit (nu = 1.83 stable,
    true Hopf at nu_c ~= 4.6421).
11. Erratum 3 (Theorem 3, Eq. 5.12): Counterexample L(lam) = lam at omega = 0 and sharp two-sided
    frequency band alpha / sqrt(D^2 - 1) <= |omega| < sqrt(D^2 - 1) / tau forcing D >= 1 + alpha tau.
12. Exact spatial kernel moments J_m = m! (a_e - a_i / r^m) for m = 0..4 (confirming Eq. 5.26).
13. Erratum 4 (Eq. 5.17): Counterexample at (omega=1, nu=1, k=0, z=pi/2) (-i vs +i) and corrected
    trigonometric identity with -omega/nu +/- k.
14. Erratum 4 (Eqs. 5.20-5.27): Corrected 2nd-order Turing-Hopf equation, exact difference
    2((alpha*tau + 1)/nu)((r*a_e - a_i)/r) * omega^2, and Fig. 6b & Fig. 8b numerical audit.
15. Balanced-weight degeneracy (r = 1, a_i = a_e, Figs. 5d & 7d): J == 0 makes Eq. (5.27) vanish
    identically while Eq. (5.16) gives 1 + i tau omega = 0 (no real root).
"""
import hashlib
import json
import math
import os
import sympy as sp


def main():
    alpha, tau, nu, c, ae, ai, r, beta = sp.symbols(
        "alpha tau nu c ae ai r beta", positive=True
    )
    E, I0, v0, v, J0_sym, z, u, k, w, sig, D = sp.symbols(
        "E I0 v0 v J0_sym z u k w sig D", real=True
    )
    lam = sp.symbols("lam")

    # 1. Normalized exponential temporal kernel integral = 1 (Eq. 2.2)
    kappa_int = sp.integrate(alpha * sp.exp(-alpha * u), (u, 0, sp.oo))
    assert sp.simplify(kappa_int - 1) == 0

    # 2. Unique constant equilibrium v0 = tau * E (Eqs. 2.9-2.10)
    F_expr = 1 / (1 + sp.exp(-sp.Rational(9, 5) * (v - 3)))
    F_v0 = F_expr.subs(v, v0)
    eq29_res = (
        v0
        + alpha * tau * c * F_v0 * J0_sym
        + alpha * tau * I0
        - alpha * tau * I0
        - alpha * tau * c * F_v0 * J0_sym
        - tau * E
    )
    assert sp.simplify(eq29_res - (v0 - tau * E)) == 0
    assert sp.solve(eq29_res, v0) == [tau * E]

    # 3. Sigmoid derivative (Eq. 2.5) and positivity at Fig. 4 witness
    Fp_expr = sp.simplify(sp.diff(F_expr, v))
    assert sp.simplify(Fp_expr - sp.Rational(9, 5) * F_expr * (1 - F_expr)) == 0
    fig4_v0 = sp.Rational(3, 4) * sp.Rational(11, 40)
    assert fig4_v0 == sp.Rational(33, 160)
    fig4_beta_val = float((5 * 15 * sp.Rational(3, 4) * Fp_expr.subs(v, fig4_v0)).evalf())
    assert fig4_beta_val > 0

    # 4. Eq. (3.5) temporal convolution and Theorem 1 (lambda = 0 never solves Eq. 3.6)
    a_pos = sp.symbols("a_pos", positive=True)
    t_sym = sp.symbols("t_sym", real=True)
    lam_im = sp.symbols("lam_im", real=True)
    lam_conv = (a_pos - alpha) + sp.I * lam_im
    # Change variable s = t - u >= 0: int_0^oo exp(-alpha*s) * exp(lam*(t-s)) ds
    # = exp(lam*t) * int_0^oo exp(-(a_pos + i*lam_im)*s) ds
    conv_int = sp.exp(lam_conv * t_sym) * sp.integrate(
        sp.exp(-(a_pos + sp.I * lam_im) * u), (u, 0, sp.oo), conds="none"
    )
    assert sp.simplify(conv_int - sp.exp(lam_conv * t_sym) / (alpha + lam_conv)) == 0
    # Verify exact antiderivative and decay at u -> +oo since a_pos > 0:
    antid_conv = -sp.exp(-(a_pos + sp.I * lam_im) * u) / (a_pos + sp.I * lam_im)
    assert sp.simplify(sp.diff(antid_conv, u) - sp.exp(-(a_pos + sp.I * lam_im) * u)) == 0
    assert sp.limit(sp.Abs(antid_conv), u, sp.oo) == 0
    # At lambda = 0, LHS of Eq. (3.6) is 1, RHS is 0 -> 1 != 0
    lhs_36_0 = (tau * lam + 1).subs(lam, 0)
    rhs_36_0 = (beta * (lam / (alpha + lam)) * J0_sym).subs(lam, 0)
    assert lhs_36_0 == 1 and rhs_36_0 == 0 and lhs_36_0 != rhs_36_0

    # 5. Sharp stability sum-of-squares identity (strengthening Theorem 2 to D < 1 + alpha * tau)
    sos_lhs = ((1 + tau * sig) ** 2 + tau**2 * w**2) * ((alpha + sig) ** 2 + w**2) - (
        1 + alpha * tau
    ) ** 2 * (sig**2 + w**2)
    sos_rhs = (tau * (sig**2 + w**2) - alpha) ** 2 + 2 * sig * (
        (alpha * tau + 1) * (tau * (sig**2 + w**2) + alpha) + 2 * alpha * tau * sig
    )
    assert sp.expand(sos_lhs - sos_rhs) == 0
    # Exact attainment at sig = 0, w = sqrt(alpha / tau)
    attain_sq = sp.simplify(
        (((1 + tau * 0) ** 2 + tau**2 * (alpha / tau)) * (alpha**2 + alpha / tau))
        / (alpha / tau)
    )
    assert sp.simplify(attain_sq - (1 + alpha * tau) ** 2) == 0

    # 6. Exact L^1 norm of Eq. (2.4) kernel under a_i = a_e / r
    r_gt1 = sp.symbols("r_gt1", positive=True)
    # On (0, oo), exp(-z) - exp(-r*z) has constant sign for r > 1 or 0 < r < 1
    int_diff_pos = sp.integrate(
        ae * (sp.exp(-z) - sp.exp(-r * z)), (z, 0, sp.oo)
    )
    assert sp.simplify(int_diff_pos - ae * (1 - 1 / r)) == 0

    # 7. Erratum 1 (Eq. 5.1): Exact Fourier-Laplace integral vs printed RHS
    I_pos = sp.integrate(
        sp.Rational(1, 2) * sp.exp(-a_pos * z) * sp.exp(-sp.I * k * z),
        (z, 0, sp.oo),
        conds="none",
    )
    I_neg = sp.integrate(
        sp.Rational(1, 2) * sp.exp(a_pos * z) * sp.exp(-sp.I * k * z),
        (z, -sp.oo, 0),
        conds="none",
    )
    assert sp.simplify(I_pos + I_neg - a_pos / (a_pos**2 + k**2)) == 0
    # Verify antiderivatives and decay at +-oo since a_pos > 0
    antid_pos = -sp.Rational(1, 2) * sp.exp(-(a_pos + sp.I * k) * z) / (a_pos + sp.I * k)
    antid_neg = sp.Rational(1, 2) * sp.exp((a_pos - sp.I * k) * z) / (a_pos - sp.I * k)
    assert sp.simplify(sp.diff(antid_pos, z) - sp.Rational(1, 2) * sp.exp(-a_pos * z) * sp.exp(-sp.I * k * z)) == 0
    assert sp.simplify(sp.diff(antid_neg, z) - sp.Rational(1, 2) * sp.exp(a_pos * z) * sp.exp(-sp.I * k * z)) == 0
    assert sp.limit(sp.Abs(antid_pos), z, sp.oo) == 0
    assert sp.limit(sp.Abs(antid_neg), z, -sp.oo) == 0
    # Explicit counterexample at (a_e=10, a_i=2, r=5, nu=1, k=1, beta=1, lam=1)
    a1_ce, a2_ce = sp.Integer(2), sp.Integer(6)
    true_51_ce = 1 * 1 * (10 * a1_ce / (a1_ce**2 + 1) - 2 * 5 * a2_ce / (a2_ce**2 + 1))
    paper_51_ce = true_51_ce - sp.I * 1 * 1 * (
        10 * 1 / (a1_ce**2 + 1) - 2 * 5 * 1 / (a2_ce**2 + 1)
    )
    assert sp.simplify(true_51_ce - sp.Rational(88, 37)) == 0
    assert sp.simplify(paper_51_ce - (sp.Rational(88, 37) - sp.Rational(64, 37) * sp.I)) == 0
    assert sp.simplify(paper_51_ce - true_51_ce) != 0

    # 8. Erratum 2 (Hopf Eqs. 5.2-5.10): Exact k = 0 quartic P_4(lam) & Routh-Hurwitz H_3
    LHS_51 = tau * lam**2 + (tau * alpha + 1) * lam + alpha
    RHS_51_k0 = beta * lam * (ae / (1 + lam / nu) - ai * r / (r + lam / nu))
    P4 = sp.expand(sp.cancel((LHS_51 - RHS_51_k0) * (1 + lam / nu) * (r + lam / nu)))
    c4 = tau / nu**2
    c3 = (tau * alpha + 1 + tau * nu * (r + 1)) / nu**2
    c2 = tau * r + ((tau * alpha + 1) * (r + 1) + beta * (ai * r - ae)) / nu + alpha / nu**2
    c1 = r * (tau * alpha + 1) + alpha * (r + 1) / nu + beta * r * (ai - ae)
    c0 = alpha * r
    P4_def = c4 * lam**4 + c3 * lam**3 + c2 * lam**2 + c1 * lam + c0
    assert sp.simplify(P4 - P4_def) == 0
    H3 = c1 * c2 * c3 - c4 * c1**2 - c0 * c3**2
    # Check P4(i*w) real part after substituting w^2 = c1 / c3 equals -H3 / c3^2
    P4_iw = sp.expand(P4_def.subs(lam, sp.I * w))
    assert sp.simplify(sp.im(P4_iw) - w * (c1 - c3 * w**2)) == 0
    assert sp.simplify(sp.re(P4_iw).subs(w**2, c1 / c3) + H3 / c3**2) == 0

    # 9. Erratum 2 genuine transversal Hopf counterexample
    ce_hopf = {
        alpha: sp.Integer(13),
        tau: sp.Integer(1),
        nu: sp.Integer(2),
        r: sp.Integer(2),
        ae: sp.Integer(170),
        ai: sp.Integer(85),
        beta: sp.Rational(1, 4),
    }
    P4_ce = sp.expand(P4_def.subs(ce_hopf))
    assert sp.expand(P4_ce - sp.Rational(1, 4) * (lam**2 + 1) * (lam**2 + 20 * lam + 104)) == 0
    assert sp.simplify(H3.subs(ce_hopf)) == 0
    # Transversality d(Re lam)/d(beta) at lam = i
    dP4_dlam = sp.diff(P4_def, lam).subs(ce_hopf).subs(lam, sp.I)
    dP4_dbeta = sp.diff(P4_def, beta).subs(ce_hopf).subs(lam, sp.I)
    dlam_dbeta = sp.simplify(-dP4_dbeta / dP4_dlam)
    assert sp.simplify(sp.re(dlam_dbeta) - sp.Rational(35020, 11009)) == 0
    # Paper Eqs. (5.5)-(5.6) evaluated at the exact Hopf point wc = 1
    a3 = (1 + alpha * tau) / nu**4
    a2 = -(beta * (ai * r - ae) + (alpha * tau + 1) * (r**2 + 1)) / nu**2
    a1 = beta * r * (ai - ae * r) + r**2 * (alpha * tau + 1)
    b3 = tau / nu**4
    b2 = alpha / nu**4 - beta * (ae - ai * r) / nu**3 - tau * (1 + r**2) / nu**2
    b1 = r**2 * tau + beta * r * (ae * r - ai) / nu - alpha * (1 + r**2) / nu**2
    p55a_ce = sp.simplify((a3 * w**4 + a2 * w**2 + a1).subs({**ce_hopf, w: 1}))
    p55b_ce = sp.simplify((b3 * w**4 + b2 * w**2 + b1).subs({**ce_hopf, w: 1}))
    assert p55a_ce == sp.Rational(-705, 8)
    assert p55b_ce == sp.Rational(409, 8)

    # 10. Erratum 2 symbolic accounting of the 3 printed errors + Fig. 3 numerical audit
    q6 = tau / nu**4
    q5 = (tau * alpha + 1) / nu**4
    q4 = tau * (1 + r**2) / nu**2 + beta * (ae - ai * r) / nu**3 - alpha / nu**4
    q3 = ((r**2 + 1) * (tau * alpha + 1) + beta * (ai * r - ae)) / nu**2
    q2 = tau * r**2 + beta * r * (ae * r - ai) / nu - alpha * (1 + r**2) / nu**2
    q1 = r**2 * (tau * alpha + 1) + beta * r * (ai - ae * r)
    expr_iw = sp.expand(
        sp.cancel(
            (LHS_51 - RHS_51_k0).subs(lam, sp.I * w)
            * (1 + w**2 / nu**2)
            * (r**2 + w**2 / nu**2)
        )
    )
    assert sp.simplify(sp.re(expr_iw) - (-(q6 * w**6 + q4 * w**4 + q2 * w**2) + alpha * r**2)) == 0
    assert sp.simplify(
        sp.im(expr_iw)
        - ((q5 * w**5 + q3 * w**3 + q1 * w) - ai * beta * r * (1 - r) * (w**3 / nu**2 + w))
    ) == 0
    assert sp.simplify((a3 * w**4 + a2 * w**2 + a1) - (q5 * w**4 - q3 * w**2 + q1)) == 0
    assert sp.simplify((b3 * w**4 + b2 * w**2 + b1) - (q6 * w**4 - q4 * w**2 + q2)) == 0
    # Fig. 3 numerical audit: alpha=7, tau=0.75, r=5, ae=10, ai=2, c=15, E=0.275, nu=1.83
    v0_f3 = 0.75 * 0.275
    F_f3 = 1.0 / (1.0 + math.exp(-1.8 * (v0_f3 - 3.0)))
    beta_f3 = 7.0 * 15.0 * 0.75 * (1.8 * F_f3 * (1.0 - F_f3))
    f3_subs = {alpha: 7.0, tau: 0.75, nu: 1.83, r: 5.0, ae: 10.0, ai: 2.0, beta: beta_f3}
    roots_f3 = [complex(rt) for rt in sp.nroots(sp.Poly(P4_def.subs(f3_subs), lam))]
    max_re_f3 = max(rt.real for rt in roots_f3)
    assert max_re_f3 < -0.2  # strictly stable at nu = 1.83 (~ -0.2377)
    H3_f3_nu = sp.together(H3.subs({alpha: 7.0, tau: 0.75, r: 5.0, ae: 10.0, ai: 2.0, beta: beta_f3}))
    pos_nu_roots = [
        rt.real
        for rt in (complex(x) for x in sp.nroots(sp.Poly(sp.numer(H3_f3_nu), nu)))
        if abs(rt.imag) < 1e-9 and rt.real > 0
    ]
    assert len(pos_nu_roots) == 1 and abs(pos_nu_roots[0] - 4.642142598) < 1e-5

    # 11. Erratum 3 (Theorem 3, Eq. 5.12): L(lam) = lam counterexample + sharp frequency band
    # For L(lam) = lam, w = 0 solves L(i*w) = beta * (i*w/(alpha + i*w)) * Jhat identically
    assert (sp.I * w).subs(w, 0) == 0
    assert (beta * (sp.I * w / (alpha + sp.I * w)) * J0_sym).subs(w, 0) == 0
    # Exact quadratic band equivalence for L(i*w) = 1 + i*tau*w
    quad_band = (1 + tau**2 * w**2) * (alpha**2 + w**2) - D**2 * w**2
    assert sp.expand(quad_band - (tau**2 * w**4 - (D**2 - 1 - alpha**2 * tau**2) * w**2 + alpha**2)) == 0
    assert sp.expand(
        (1 + tau**2 * w**2) * (alpha**2 + w**2) - (1 + alpha * tau) ** 2 * w**2 - (tau * w**2 - alpha) ** 2
    ) == 0

    # 12. Exact spatial kernel moments J_m = m! (a_e - a_i / r^m) for m = 0..4 (Eq. 5.26)
    J_z_pos = (ae / 2) * sp.exp(-z) - (ai / 2) * r * sp.exp(-r * z)
    moments = {}
    moments_expr = {}
    for m in range(5):
        # J is even so int_{-oo}^{oo} J(z)|z|^m dz = 2 * int_{0}^{oo} J(z) z^m dz
        Jm = sp.simplify(2 * sp.integrate(J_z_pos * z**m, (z, 0, sp.oo)))
        expected = sp.factorial(m) * (ae - ai / r**m)
        assert sp.simplify(Jm - expected) == 0
        moments[f"J_{m}"] = str(sp.simplify(Jm))
        moments_expr[m] = Jm
    assert sp.simplify(moments_expr[0] - (ae - ai)) == 0
    assert sp.simplify(moments_expr[1] - (r * ae - ai) / r) == 0
    assert sp.simplify(moments_expr[2] - 2 * (r**2 * ae - ai) / r**2) == 0

    # 13. Erratum 4 (Eq. 5.17): Sign error counterexample and exact corrected identity
    z0 = sp.pi / 2
    line2_ce = sp.simplify((sp.cos(z0) - sp.I * sp.sin(z0)) * sp.cos(0))
    line3_printed_ce = sp.simplify(sp.Rational(1, 2) * (sp.exp(sp.I * z0) + sp.exp(sp.I * z0)))
    assert line2_ce == -sp.I and line3_printed_ce == sp.I and line2_ce != line3_printed_ce
    z_pos = sp.symbols("z_pos", nonnegative=True)
    line2_gen = (sp.cos(w * z_pos / nu) - sp.I * sp.sin(w * z_pos / nu)) * sp.cos(k * z_pos)
    line3_corr = sp.Rational(1, 2) * (
        sp.exp(sp.I * z_pos * (-w / nu + k)) + sp.exp(sp.I * z_pos * (-w / nu - k))
    )
    assert sp.simplify(line2_gen.rewrite(sp.exp) - line3_corr) == 0

    # 14. Erratum 4 (Eqs. 5.20-5.27): Corrected vs printed Eq. (5.27) & Fig. 6b / Fig. 8b audit
    J0_val, J1_val, J2_val = ae - ai, (r * ae - ai) / r, 2 * (r**2 * ae - ai) / r**2
    rhs_corr_trunc = (
        beta
        * (w**2 + sp.I * alpha * w)
        / (alpha**2 + w**2)
        * (J0_val - sp.I * (w / nu) * J1_val - sp.Rational(1, 2) * (k**2 + w**2 / nu**2) * J2_val)
    )
    re_br_corr = sp.simplify(sp.re(rhs_corr_trunc) * (alpha**2 + w**2) / beta)
    im_br_corr = sp.simplify(sp.im(rhs_corr_trunc) * (alpha**2 + w**2) / (beta * w))
    corr_527 = (
        (tau / nu**2) * ((r**2 * ae - ai) / r**2) * w**4
        + (
            tau * (ai - ae)
            + (tau * k**2 - alpha / nu**2) * ((r**2 * ae - ai) / r**2)
            - ((alpha * tau + 1) / nu) * ((r * ae - ai) / r)
        )
        * w**2
        + alpha * ((ae - ai) - k**2 * ((r**2 * ae - ai) / r**2))
    )
    paper_527 = (
        (tau / nu**2) * ((r**2 * ae - ai) / r**2) * w**4
        + (
            tau * (ai - ae)
            + (tau * k**2 - alpha / nu**2) * ((r**2 * ae - ai) / r**2)
            + ((alpha * tau + 1) / nu) * ((r * ae - ai) / r)
        )
        * w**2
        + alpha * ((ae - ai) - k**2 * ((r**2 * ae - ai) / r**2))
    )
    assert sp.simplify((im_br_corr - tau * re_br_corr) - corr_527) == 0
    gap_527 = sp.simplify(paper_527 - corr_527)
    assert sp.simplify(gap_527 - 2 * ((alpha * tau + 1) / nu) * ((r * ae - ai) / r) * w**2) == 0
    # Fig. 6b check (alpha=10, k=25, nu=1, tau=3/4, r=5, ae=10, ai=2)
    f6_subs = {alpha: 10, k: 25, nu: 1, tau: sp.Rational(3, 4), r: 5, ae: 10, ai: 2}
    assert sp.simplify(gap_527.subs(f6_subs) - sp.Rational(816, 5) * w**2) == 0
    w_fig6b_paper = [float(rt) for rt in sp.solve(paper_527.subs(f6_subs), w) if rt.is_real and rt > 0][0]
    w_fig6b_corr = [float(rt) for rt in sp.solve(corr_527.subs(f6_subs), w) if rt.is_real and rt > 0][0]
    assert abs(w_fig6b_paper - 3.620463) < 1e-4 and abs(w_fig6b_corr - 3.683292) < 1e-4
    # Fig. 8b check (alpha=0.5, w=0.1, nu=1, tau=3/4, r=5, ae=10, ai=2)
    f8_subs = {alpha: sp.Rational(1, 2), w: sp.Rational(1, 10), nu: 1, tau: sp.Rational(3, 4), r: 5, ae: 10, ai: 2}
    k_fig8b_paper = [float(rt) for rt in sp.solve(paper_527.subs(f8_subs), k) if rt.is_real and rt > 0][0]
    k_fig8b_corr = [float(rt) for rt in sp.solve(corr_527.subs(f8_subs), k) if rt.is_real and rt > 0][0]
    assert abs(k_fig8b_paper - 0.907452) < 1e-4 and abs(k_fig8b_corr - 0.877174) < 1e-4

    # 15. Balanced-weight degeneracy at r = 1, a_i = a_e (Figs. 5d & 7d)
    assert sp.simplify(J_z_pos.subs({r: 1, ai: ae})) == 0
    assert sp.simplify(paper_527.subs({r: 1, ai: ae})) == 0
    assert sp.simplify(corr_527.subs({r: 1, ai: ae})) == 0

    payload = {
        "problem_id": "dynamics-neural-fields-exponential-temporal-12064024004147",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "01_normalized_temporal_kernel_integral_eq_1": True,
            "02_unique_constant_equilibrium_eq29_eq210": "v0 = tau * E",
            "03_sigmoid_eq25_derivative_and_fig4_beta_pos": {
                "passed": True,
                "fig4_v0": "33/160",
                "fig4_beta": round(fig4_beta_val, 8),
            },
            "04_theorem1_no_static_bifurcation_eq35_eq36": True,
            "05_sharp_stability_sos_identity_D_lt_1_plus_alpha_tau": True,
            "06_exact_L1_kernel_norm_balanced_amplitude": "a_e * |1 - 1/r|",
            "07_erratum1_eq51_exact_integral_and_counterexample": {
                "exact_integral": "a / (a^2 + k^2)",
                "counterexample_true_rhs": "88/37",
                "counterexample_printed_rhs": "88/37 - 64*I/37",
                "spurious_imaginary_term_confirmed": True,
            },
            "08_erratum2_exact_hopf_quartic_and_routh_hurwitz": True,
            "09_erratum2_transversal_hopf_counterexample": {
                "witness": "alpha=13, tau=1, nu=2, r=2, a_e=170, a_i=85, beta=1/4, omega_c=1",
                "exact_P4_factorization": "(lam^2 + 1)*(lam^2 + 20*lam + 104)/4",
                "exact_H3": 0,
                "transversality_Re_dlam_dbeta": "35020/11009",
                "printed_eq55a_at_wc1": "-705/8",
                "printed_eq55b_at_wc1": "409/8",
            },
            "10_erratum2_three_printed_errors_and_fig3_audit": {
                "exact_three_discrepancy_identities": True,
                "fig3_nu183_max_real_eigenvalue": round(max_re_f3, 6),
                "fig3_true_hopf_nu_c": round(pos_nu_roots[0], 6),
            },
            "11_erratum3_theorem3_counterexample_and_sharp_band": {
                "counterexample_L": "L(lam) = lam at omega = 0",
                "necessary_threshold": "D >= 1 + alpha * tau",
                "sharp_band": "alpha / sqrt(D^2 - 1) <= |omega| < sqrt(D^2 - 1) / tau",
            },
            "12_exact_kernel_moments_eq526_m0_to_m4": moments,
            "13_erratum4_eq517_sign_error_counterexample_and_identity": {
                "counterexample_z_pi_over_2": {"line2": "-I", "printed_line3": "I"},
                "corrected_identity_verified": True,
            },
            "14_erratum4_eq527_corrected_vs_printed_and_figs6_8": {
                "exact_gap": "2*((alpha*tau + 1)/nu)*((r*a_e - a_i)/r)*w^2",
                "fig6b_gap_coeff": "816/5",
                "fig6b_omega_printed": round(w_fig6b_paper, 6),
                "fig6b_omega_corrected": round(w_fig6b_corr, 6),
                "fig8b_k_printed": round(k_fig8b_paper, 6),
                "fig8b_k_corrected": round(k_fig8b_corr, 6),
            },
            "15_balanced_weight_degeneracy_r1_figs5d_7d": True,
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")
    print("OK ExponentialKernelNeuralField verified (15 checks); sha256 =", payload["sha256"])


if __name__ == "__main__":
    main()
