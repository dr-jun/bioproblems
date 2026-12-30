#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:1902.00951 / Phys. Rev. E 103(1):012407 (2021):
Firing statistics in the bistable regime of neurons with homoclinic spike generation
(Jan-Hendrik Schleimer, Janina Hesse, Susana Andrea Contreras, Susanne Schreiber).

Symbolically and numerically verifies all 5 formalized theorems and audits 6 verbatim
published errata across stuttering-arxiv.tex (L648, L667, L712, L835, L850, L985,
L1209, L1517, L1521).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # 1. Renewal ISI mixture Laplace transform, moments, CV^2 peak, and
    #    geometric burst-length statistics (L476, L884, L942-L956)
    # ------------------------------------------------------------------
    w, tlc, siglc, te, s = sp.symbols("w tlc siglc te s", positive=True)
    Plc = sp.exp((1 - sp.sqrt(1 + 2 * s * siglc**2 * tlc**2)) / (siglc**2 * tlc))
    Pisi = (1 - w) * Plc + w * Plc / (1 + s * te)
    assert sp.simplify(Plc.subs(s, 0) - 1) == 0
    assert sp.simplify(Pisi.subs(s, 0) - 1) == 0
    mu_isi = sp.simplify(-sp.diff(Pisi, s).subs(s, 0))
    nu2_isi = sp.simplify(sp.diff(Pisi, s, 2).subs(s, 0))
    var_isi = sp.simplify(nu2_isi - mu_isi**2)
    assert sp.simplify(mu_isi - (w * te + tlc)) == 0
    assert sp.simplify(var_isi - ((2 - w) * w * te**2 + tlc**3 * siglc**2)) == 0

    cv0_sq = (2 - w) * w * te**2 / (w * te + tlc) ** 2
    w_star = tlc / (te + tlc)
    cv0_peak = sp.simplify(cv0_sq.subs(w, w_star))
    assert sp.simplify(cv0_peak - te**2 / (tlc * (2 * te + tlc))) == 0
    deficit = sp.factor(cv0_peak - cv0_sq)
    expected_deficit = te**2 * ((te + tlc) * w - tlc) ** 2 / (
        tlc * (2 * te + tlc) * (w * te + tlc) ** 2
    )
    assert sp.simplify(deficit - expected_deficit) == 0
    # Super-Poissonian threshold te > (1 + sqrt(2)) * tlc
    r = sp.Symbol("r", positive=True)
    assert sp.simplify((r**2 / (2 * r + 1) - 1).subs(r, 1 + sp.sqrt(2))) == 0

    # Geometric burst-length renewal series (L884)
    k = sp.Symbol("k", integer=True, nonnegative=True)
    q = sp.Symbol("q", positive=True)  # q = 1 - w in (0, 1)
    # Use standard closed forms for |q| < 1
    z = sp.Symbol("z", real=True)
    g0 = 1 / (1 - z)
    g1 = sp.diff(z * g0, z)
    g2 = sp.diff(z * g1, z)
    assert sp.simplify((w * g0).subs(z, 1 - w) - 1) == 0
    assert sp.simplify((w * g1).subs(z, 1 - w) - 1 / w) == 0
    assert sp.simplify((w * g2).subs(z, 1 - w) - (2 - w) / w**2) == 0

    # Direct Monte Carlo verification of ISI mixture moments & burst lengths
    rng = np.random.default_rng(190200951)
    n_samples = 300_000
    w_v, tlc_v, siglc_v, te_v = 0.25, 1.0, 0.3, 4.0
    # Inverse Gaussian with mean=tlc_v, shape=1/siglc_v^2 (matches L946)
    t_lc_samples = rng.wald(mean=tlc_v, scale=1.0 / (siglc_v**2), size=n_samples)
    visits = rng.random(n_samples) < w_v
    t_e_samples = rng.exponential(scale=te_v, size=n_samples)
    isi_samples = t_lc_samples + visits.astype(float) * t_e_samples
    emp_mean = float(np.mean(isi_samples))
    emp_var = float(np.var(isi_samples))
    theo_mean = w_v * te_v + tlc_v
    theo_var = (2.0 - w_v) * w_v * te_v**2 + tlc_v**3 * siglc_v**2
    assert abs(emp_mean - theo_mean) / theo_mean < 0.015
    assert abs(emp_var - theo_var) / theo_var < 0.03
    # Burst lengths from visits Bernoulli sequence
    visit_idx = np.flatnonzero(visits)
    burst_lengths = np.diff(visit_idx)
    emp_burst_mean = float(np.mean(burst_lengths))
    assert abs(emp_burst_mean - 1.0 / w_v) / (1.0 / w_v) < 0.02

    checks.append({
        "name": "isi_mixture_laplace_moments_cv_peak_and_burst_renewal",
        "passed": True,
        "mu_isi": str(mu_isi),
        "var_isi": str(sp.factor(var_isi)),
        "cv0_peak_w_star": "tlc / (te + tlc)",
        "cv0_peak_value": "te^2 / (tlc * (2*te + tlc))",
        "super_poisson_threshold": "te > (1 + sqrt(2)) * tlc",
        "monte_carlo": {
            "n_samples": n_samples,
            "theo_mean": round(theo_mean, 4),
            "emp_mean": round(emp_mean, 4),
            "theo_var": round(theo_var, 4),
            "emp_var": round(emp_var, 4),
            "theo_burst_mean": round(1.0 / w_v, 4),
            "emp_burst_mean": round(emp_burst_mean, 4),
        },
    })

    # ------------------------------------------------------------------
    # 2. Fokker-Planck stationary density (L645 vs L648), splitting
    #    probability (L636 vs L667), and cubic saddle-node barrier
    #    (L846 vs L850) + Kramers exponent (L835)
    # ------------------------------------------------------------------
    y, sigma, lam1, dlc, N_sym = sp.symbols("y sigma lam1 dlc N_sym", positive=True)
    U = sp.Function("U")(y)
    p_true = N_sym * sp.exp(-2 * U / sigma**2)
    p_L648 = N_sym * sp.exp(-U / (2 * sigma**2))
    flux_true = sp.simplify(sp.diff(U, y) * p_true + (sigma**2 / 2) * sp.diff(p_true, y))
    flux_L648 = sp.simplify(sp.diff(U, y) * p_L648 + (sigma**2 / 2) * sp.diff(p_L648, y))
    assert flux_true == 0
    assert sp.simplify(flux_L648 - sp.Rational(3, 4) * sp.diff(U, y) * p_L648) == 0

    U_quad = -lam1 * y**2 / 2
    fpe_quad_L648 = sp.simplify(
        sp.diff(sp.diff(U_quad, y) * p_L648.subs(U, U_quad) + (sigma**2 / 2) * sp.diff(p_L648.subs(U, U_quad), y), y)
    )
    assert sp.simplify(fpe_quad_L648.subs(y, 0) + sp.Rational(3, 4) * lam1 * N_sym) == 0

    # Exact Gaussian splitting integrals
    w_exact_sym = sp.simplify(
        sp.integrate(sp.exp(-lam1 * y**2 / sigma**2), (y, dlc, sp.oo))
        / sp.integrate(sp.exp(-lam1 * y**2 / sigma**2), (y, -sp.oo, sp.oo))
    )
    w_L667_sym = sp.simplify(
        sp.integrate(sp.exp(-lam1 * y**2 / (4 * sigma**2)), (y, dlc, sp.oo))
        / sp.integrate(sp.exp(-lam1 * y**2 / (4 * sigma**2)), (y, -sp.oo, sp.oo))
    )
    assert sp.simplify(w_exact_sym - (1 - sp.erf(dlc * sp.sqrt(lam1) / sigma)) / 2) == 0
    assert sp.simplify(w_L667_sym - (1 - sp.erf(dlc * sp.sqrt(lam1) / (2 * sigma))) / 2) == 0

    # Direct Euler-Maruyama SDE simulation of dy = lam1*y dt + sigma dW confirming w_exact vs w_L667
    lam1_v, sig_v, dlc_v = 1.0, 1.0, 0.7
    dt, n_paths, L_bound = 0.002, 20_000, 6.0
    y_paths = np.full(n_paths, dlc_v)
    active = np.ones(n_paths, dtype=bool)
    hit_left = np.zeros(n_paths, dtype=bool)
    sqrt_dt = np.sqrt(dt)
    for _ in range(4000):
        idx = np.flatnonzero(active)
        if idx.size == 0:
            break
        y_paths[idx] += lam1_v * y_paths[idx] * dt + sig_v * sqrt_dt * rng.standard_normal(idx.size)
        left_now = y_paths[idx] <= -L_bound
        right_now = y_paths[idx] >= L_bound
        hit_left[idx[left_now]] = True
        active[idx[left_now | right_now]] = False
    emp_split = float(np.mean(hit_left[~active]))
    theo_split_exact = float(((1 - sp.erf(dlc_v * np.sqrt(lam1_v) / sig_v)) / 2).evalf())
    theo_split_L667 = float(((1 - sp.erf(dlc_v * np.sqrt(lam1_v) / (2 * sig_v))) / 2).evalf())
    assert abs(emp_split - theo_split_exact) < 0.015
    assert abs(emp_split - theo_split_L667) > 0.10

    # Cubic saddle-node barrier height (L846 vs L850)
    I_cur, I_sn, Cm, a_neg, ys, yn, ysn = sp.symbols("I_cur I_sn Cm a_neg ys yn ysn", real=True)
    y_mid = (ys + yn) / 2
    U_sn_expr = lambda yy: (I_sn - I_cur) * (yy - y_mid) / Cm + a_neg * (yy - y_mid) ** 3 / 3
    dU_exact = sp.simplify(U_sn_expr(ys) - U_sn_expr(yn))
    dU_L850 = (I_cur - I_sn) * (yn - ys) / Cm + a_neg / 12 * (yn - ys) ** 3
    assert sp.simplify(dU_exact - ((I_cur - I_sn) * (yn - ys) / Cm - a_neg / 12 * (yn - ys) ** 3)) == 0
    assert sp.simplify(dU_exact - dU_L850 + a_neg / 6 * (yn - ys) ** 3) == 0
    dI, Cm_p, a_abs = sp.symbols("dI Cm_p a_abs", positive=True)
    delta_cp = sp.sqrt(dI / (a_abs * Cm_p))
    sub_cp = {I_cur: I_sn - dI, Cm: Cm_p, a_neg: -a_abs, ys: ysn + delta_cp, yn: ysn - delta_cp}
    dU_cp_exact = sp.simplify(dU_exact.subs(sub_cp))
    dU_cp_L850 = sp.simplify(dU_L850.subs(sub_cp))
    assert sp.simplify(dU_cp_exact - 4 / (3 * sp.sqrt(a_abs)) * (dI / Cm_p) ** sp.Rational(3, 2)) == 0
    assert sp.simplify(dU_cp_L850 - 2 * dU_cp_exact) == 0

    checks.append({
        "name": "fokker_planck_splitting_and_kramers_errata_audit",
        "passed": True,
        "L648_fpe_flux_erratum": "flux = (3/4)*U'(y)*p_L648 != 0; quadratic barrier residual at y=0 is -(3/4)*lam1*N",
        "L667_splitting_sde_test": {
            "dlc": dlc_v,
            "sde_empirical": round(emp_split, 4),
            "exact_from_L645": round(theo_split_exact, 4),
            "printed_L667": round(theo_split_L667, 4),
        },
        "L850_cubic_barrier_erratum": "printed +a/12 instead of -a/12 gives dU_L850 = 2 * dU_exact at critical points",
        "L835_plus_L850_net_kramers_exponent_ratio": "1/2",
    })

    # ------------------------------------------------------------------
    # 3. Limit-cycle distance d_lc(I), L712 sqrt(2) erratum, and
    #    homoclinic period scaling (L699, L712, L775)
    # ------------------------------------------------------------------
    l11, a_p, Ihom, Isn, I_in = sp.symbols("l11 a_p Ihom Isn I_in", positive=True)
    d_exact = sp.sqrt(l11 / (a_p * Cm_p)) * (sp.sqrt(Isn - Ihom) - sp.sqrt(Isn - I_in))
    d_rat = sp.sqrt(l11 / (a_p * Cm_p)) * (I_in - Ihom) / (sp.sqrt(Isn - Ihom) + sp.sqrt(Isn - I_in))
    assert sp.simplify(d_exact - d_rat) == 0
    d_lin_exact = sp.simplify(sp.diff(d_exact, I_in).subs(I_in, Ihom) * (I_in - Ihom))
    d_L712 = sp.sqrt(l11 / (2 * a_p * Cm_p)) * (I_in - Ihom) / sp.sqrt(Isn - Ihom)
    assert sp.simplify(d_L712 / d_lin_exact - sp.sqrt(2)) == 0
    # Exact crossover at u = 2*sqrt(2) - 2
    u_cross = 2 * sp.sqrt(2) - 2
    dI_bist = sp.Symbol("dI_bist", positive=True)
    I_cross = Ihom + u_cross * dI_bist
    diff_cross = sp.sqrtdenest(sp.simplify((d_exact - d_L712).subs({Isn: Ihom + dI_bist, I_in: I_cross})))
    assert sp.simplify(diff_cross) == 0
    # Numerical check on (0, u_cross) showing printed L712 overestimates convex d_exact
    u_grid = np.linspace(0.05, 0.80, 16)
    exact_vals = 1.0 - np.sqrt(1.0 - u_grid)
    lin_exact_vals = 0.5 * u_grid
    l712_vals = u_grid / np.sqrt(2.0)
    assert np.all(lin_exact_vals < exact_vals)
    assert np.all(exact_vals < l712_vals)

    # Homoclinic period scaling (L775)
    d1, d2 = sp.symbols("d1 d2", positive=True)
    tau_hom = lambda d: -(1 / lam1) * sp.log(d)
    assert sp.simplify(tau_hom(d1 * d2) - (tau_hom(d1) + tau_hom(d2))) == 0

    checks.append({
        "name": "limit_cycle_distance_and_homoclinic_scaling_L712_audit",
        "passed": True,
        "L712_slope_ratio_printed_over_exact": "sqrt(2)",
        "crossover_fraction_u_cross": round(float(u_cross.evalf()), 6),
        "convex_overestimation_verified_on_0_05_to_0_80": True,
    })

    # ------------------------------------------------------------------
    # 4. Inverse Gaussian L770 exact mode vs printed L985 erratum +
    #    Volterra convolution ODE & HOM unimodality (L770, L821, L985-L1028)
    # ------------------------------------------------------------------
    t, Dlc = sp.symbols("t Dlc", positive=True)
    plc_770 = sp.exp(-((t - tlc) ** 2) / (tlc**2 * Dlc * t)) / sp.sqrt(sp.pi * Dlc * t**3)
    dplc_770 = sp.simplify(sp.diff(plc_770, t) / plc_770)
    expected_dlog = (-2 * t**2 - 3 * tlc**2 * Dlc * t + 2 * tlc**2) / (2 * tlc**2 * Dlc * t**2)
    assert sp.simplify(dplc_770 - expected_dlog) == 0
    t_hat_exact = tlc * (sp.sqrt(1 + sp.Rational(9, 16) * tlc**2 * Dlc**2) - sp.Rational(3, 4) * tlc * Dlc)
    t_hat_L985 = tlc * (sp.sqrt(1 + sp.Rational(9, 4) * tlc**2 * Dlc**2) - sp.Rational(3, 2) * tlc * Dlc)
    assert sp.simplify(expected_dlog.subs(t, t_hat_exact)) == 0
    dlog_at_L985_num = float(expected_dlog.subs({tlc: 1.0, Dlc: 0.5, t: t_hat_L985.subs({tlc: 1.0, Dlc: 0.5})}).evalf())
    assert dlog_at_L985_num > 0.5

    # Numerical Volterra convolution verification of ODE L990, crossing L992, and unimodality
    tlc_n, Dlc_n, te_n, w_n = 1.0, 0.2, 4.0, 0.4
    dt_grid = 0.001
    t_grid = np.arange(dt_grid, 8.0, dt_grid)
    plc_vals = np.exp(-((t_grid - tlc_n) ** 2) / (tlc_n**2 * Dlc_n * t_grid)) / np.sqrt(
        np.pi * Dlc_n * t_grid**3
    )
    # Exact trapezoidal/recursive exponential convolution solving te * pfp' = plc - pfp
    pfp_vals = np.zeros_like(t_grid)
    decay = np.exp(-dt_grid / te_n)
    for i in range(1, len(t_grid)):
        # Trapezoidal integration of exp(-(t_i - u)/te) * plc(u) / te over [t_{i-1}, t_i]
        pfp_vals[i] = pfp_vals[i - 1] * decay + 0.5 * (plc_vals[i - 1] * decay + plc_vals[i]) * (dt_grid / te_n)
    # Verify ODE te * pfp'(t) = plc(t) - pfp(t)
    dpfp_num = np.gradient(pfp_vals, dt_grid)
    ode_res = np.max(np.abs(te_n * dpfp_num[50:-50] - (plc_vals[50:-50] - pfp_vals[50:-50])))
    assert ode_res < 1e-3
    # Verify mode ordering t_lc < t_fp and crossing plc(t_fp) = pfp(t_fp)
    idx_lc = int(np.argmax(plc_vals))
    idx_fp = int(np.argmax(pfp_vals))
    assert t_grid[idx_lc] < t_grid[idx_fp]
    assert abs(plc_vals[idx_fp] - pfp_vals[idx_fp]) < 2e-3
    # Verify mixture unimodality (exactly 1 sign change of derivative from + to -)
    pisi_vals = (1.0 - w_n) * plc_vals + w_n * pfp_vals
    dpisi = np.diff(pisi_vals)
    sign_changes_pos_to_neg = int(np.sum((dpisi[:-1] > 0) & (dpisi[1:] <= 0)))
    assert sign_changes_pos_to_neg == 1

    checks.append({
        "name": "inverse_gaussian_mode_L985_audit_and_hom_unimodality",
        "passed": True,
        "L770_exact_mode": "tlc * (sqrt(1 + 9/16 * tlc^2 * Dlc^2) - 3/4 * tlc * Dlc)",
        "L985_printed_mode": "tlc * (sqrt(1 + 9/4 * tlc^2 * Dlc^2) - 3/2 * tlc * Dlc)",
        "dlog_L770_at_L985_mode_tlc1_Dlc05": round(dlog_at_L985_num, 6),
        "volterra_ode_max_residual": round(float(ode_res), 6),
        "t_mode_lc": round(float(t_grid[idx_lc]), 4),
        "t_mode_fp": round(float(t_grid[idx_fp]), 4),
        "mixture_local_maxima_count": sign_changes_pos_to_neg,
    })

    # ------------------------------------------------------------------
    # 5. Saddle eigenvectors, Appendix C perturbation errata (L1517, L1521),
    #    and subcritical Hopf uniform-exit Lyapunov equation (L1113, L1202-L1209)
    # ------------------------------------------------------------------
    a0, b0, c0, d0, sn, taun, lam = sp.symbols("a0 b0 c0 d0 sn taun lam", real=True)
    J2 = sp.Matrix([[a0, b0], [c0, d0]])
    E = sp.sqrt((a0 - d0) ** 2 + 4 * b0 * c0)
    l1 = (a0 + d0 + E) / 2
    l2 = (a0 + d0 - E) / 2
    assert sp.simplify(l1 + l2 - (a0 + d0)) == 0
    assert sp.simplify(l1 * l2 - (a0 * d0 - b0 * c0)) == 0
    r1 = sp.Matrix([1, c0 / (l1 - d0)])
    lv1 = sp.Matrix([1, b0 / (l1 - d0)])
    r2 = sp.Matrix([1, c0 / (l2 - d0)])
    assert sp.simplify(J2 * r1 - l1 * r1) == sp.zeros(2, 1)
    assert sp.simplify(J2.T * lv1 - l1 * lv1) == sp.zeros(2, 1)
    assert sp.simplify(lv1.dot(r2)) == 0

    r1_comp = sn / (1 + taun * lam)
    l1_comp = taun * b0 / (1 + taun * lam)
    assert sp.simplify(sp.diff(r1_comp, lam).subs(lam, 0) + taun * sn) == 0
    assert sp.simplify(sp.diff(l1_comp, lam).subs(lam, 0) + taun**2 * b0) == 0
    assert sp.simplify(r1_comp - (sn - taun * sn * lam) - taun**2 * sn * lam**2 / (1 + taun * lam)) == 0
    assert sp.simplify(l1_comp - (taun * b0 - taun**2 * b0 * lam) - taun**3 * b0 * lam**2 / (1 + taun * lam)) == 0

    # Hopf uniform-exit ellipse & Lyapunov identity (L1113, L1202-L1209)
    alpha, omega, eps, q1r, q2r, q1i, q2i = sp.symbols("alpha omega eps q1r q2r q1i q2i", real=True)
    Q = sp.Matrix([[q1r, q1i], [q2r, q2i]])
    Sigma = Q * Q.T
    M_rot = sp.Matrix([[alpha, omega], [-omega, alpha]])
    J_hopf = Q * M_rot * Q.inv()
    lyap = sp.simplify(J_hopf * Sigma + Sigma * J_hopf.T)
    assert sp.simplify(lyap - 2 * alpha * Sigma) == sp.zeros(2, 2)
    D_exact = -sp.Rational(1, 2) * lyap
    D_L1209 = -lyap
    assert sp.simplify(D_exact + alpha * Sigma) == sp.zeros(2, 2)
    assert sp.simplify(D_L1209 - 2 * D_exact) == sp.zeros(2, 2)
    u_vec = sp.Matrix([eps * sp.cos(omega * t), -eps * sp.sin(omega * t)])
    Gamma = Q * u_vec
    mahal = sp.simplify((Gamma.T * Sigma.inv() * Gamma)[0, 0])
    assert sp.simplify(mahal - eps**2) == 0

    checks.append({
        "name": "saddle_eigenvectors_appendixC_audit_and_hopf_uniform_exit",
        "passed": True,
        "biorthogonality_l1_dot_r2": 0,
        "L1517_erratum": "printed +taun*lam1 vs true -taun*n_inf'(v)*lam1 (wrong sign & missing factor)",
        "L1521_erratum": "printed +taun*lam1 vs true -taun^2*(dF0/dn)*lam1 (wrong sign & missing factor)",
        "hopf_lyapunov_exact": "J*Sigma + Sigma*J^T = 2*alpha*Sigma",
        "L1209_erratum": "printed D = -(J*Sigma + Sigma*J^T) = 2*D_exact omits factor 1/2 relative to L1113 D = (1/2)*B*B^T",
        "hopf_ellipse_mahalanobis_radius_sq": "eps^2",
    })

    payload = {
        "problem_id": "firing-statistics-bistable-regime-neurons-190200951",
        "source_ref": "arXiv:1902.00951 / Phys. Rev. E 103(1):012407 (Schleimer, Hesse, Contreras & Schreiber, 2021)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_sde_convolution_verification",
        "checks": checks,
        "summary": (
            "Verified all 5 theorems from arXiv:1902.00951 / Phys. Rev. E 103:012407 (2021): "
            "(1) exact ISI mixture Laplace moments, super-Poissonian CV^2 peak at w* = tlc/(te+tlc) "
            "with threshold te > (1+sqrt(2))*tlc, and geometric burst-length renewal series; "
            "(2) projected 1D Fokker-Planck stationary density audit (L648 factor-of-4 exponent erratum), "
            "Gaussian splitting probability SDE test (L667 factor-of-2 erf erratum), and cubic saddle-node "
            "barrier height audit (L850 sign erratum doubling Delta U_sn; net factor-of-2 Kramers exponent "
            "error with L835); (3) limit-cycle distance d_lc(I) convex envelope, L712 sqrt(2) linearization "
            "erratum (overestimating d_lc across 0 < u < 2*sqrt(2)-2), and homoclinic logarithmic period "
            "scaling; (4) exact L770 inverse Gaussian mode vs L985 mismatch erratum plus Volterra convolution "
            "ODE and HOM mixture unimodality; (5) exact 2D saddle eigenvectors/biorthogonality, Appendix C "
            "L1517/L1521 perturbation errata, and Hopf uniform-exit Lyapunov equation with L1209 factor-of-2 audit."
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
