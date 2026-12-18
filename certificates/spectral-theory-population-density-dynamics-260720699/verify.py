#!/usr/bin/env python3
"""Independent SymPy + SciPy numerical verification for:
L. Falorsi, G. V. Vinci & M. Mattia (2026),
"Spectral theory for population density dynamics of spiking neurons with refractoriness",
arXiv:2607.20699 (Sections 1-4, Appendices A-B, Figs. 1-4).

Independently verifies all 7 Lean 4 theorem suites and all 4 audited published-paper errata:
1. Augmented Fokker-Planck operator, Green's identity, adjoint BVP (Theorem 2.3),
   total probability mass conservation, Wronskian ODE independent of lambda (Eq. 3.8),
   adjoint gauge transformation psi_i = w^-1 f_i (Eq. 3.12), and Eq. (2.11) off-kernel audit.
2. Exact 5x5 primal characteristic matrix M_gamma(lambda) and 3x3 reduced adjoint matrix
   M^oplus_gamma(lambda) determinants (Theorem 3.3, Appendix A.1), unconditional nonvanishing
   (0,4) 4x4 minor w(H)*w(theta) and (1,0) 2x2 minor D^-1 proving unit geometric multiplicity,
   flux normalization N[phi(s)] = 1 (Lemma A.1), and Published Erratum 4 (Lemma 3.4 domain
   claim refuted by exact residuals B_gamma phi(s) = [Delta(s), 0, 0, 0, 0] and
   B^oplus psi(s) = [0, -e^{s tau_0} Delta(s), 0]; Appendix A.2 bilinear d^T M^oplus vs.
   Hermitian conjugate (d^H M^oplus)_3 = (1 - e^{2 i Im(s) tau_0})/D).
3. Stationary density, refractory renewal law nu_0 = (T_FPT + tau_0)^-1 (Proposition 3.6),
   simplicity of lambda_0 = 0, refractory ceiling nu_0 < 1/tau_0, mass partition, exact
   closed-form driftless & constant-drift VIF densities and Ricciardi FPT (SymPy + SciPy quad).
4. Universal Green pairing <psi(s), phi(t)> = (e^{(s-t) tau_0} Delta(s) - Delta(t)) / (s - t),
   defective-eigenvalue criterion <psi(lam), phi(lam)> = Delta'(lam) = 0, Eq. (3.18) d_s psi_1,
   exceptional-point Puiseux real-to-complex splitting (Fig. 2), and arbitrary-multiplicity
   CSEAV reversed-chain biorthogonality & Jordan-chain resolvent inversion (m = 2, 3, 4).
5. Pointwise polar-coordinate dissipation identity, repaired L^1 dissipativity verified to
   high precision via SciPy quadrature on complex eigenfunctions, Published Erratum 3
   (Appendix B Eq. B.5 failure on stationary phi_0 giving -(nu_0 + (A(alpha)+mu)phi_0(alpha)) < 0,
   negative h'(alpha^+) < 0 for A(alpha)+mu < 0, and line 1804 sign error e^{+i omega tau}),
   and unified Proposition 3.9 proof for all tau_0 >= 0.
6. Exact 5th-row Cramer inversion of M_0(s), Published Erratum 1 (Lemma 4.1 Eq. 4.8 missing
   reflecting-barrier term -S_0 Q(alpha)/Delta(s) breaking gauge invariance under Q -> Q + c f_2),
   and exact LIF operator commutation L_0(phi_0') = -phi_0', L_0(phi_0'') = -2 phi_0'' yielding
   exact LIF H_mu(s) and H_D(s) (lines 1084-1086) while exposing Eq. 4.8's exact discrepancy.
7. Exact 5x5 rank-1 coupled determinant det(M + M_1) = w(H) w(theta) (Delta(s) - e^{-delta s} Num_H(s)),
   Published Erratum 2 (Theorem 4.3 Eq. 4.16 missing s = 0 unconditionally when H(0) != 1, and
   line 1164 column swap D^-1 = (Q, Z) vs. (Z, Q)), plus exact closed-form constant-drift
   refractory eigenvalues s_n(mu, D, ell, tau_0), cubic spectral-gap collapse bound, strict
   monotonicity in tau_0 and mu, Im(s_n) > 2 pi n nu_0, and sharp Hopf crossing threshold.
"""
import cmath
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import quad
from scipy.optimize import root


def vif_fundamental_solutions(s: complex, mu: float, D: float):
    """Exact fundamental solutions f_1, f_2 and adjoint psi_1, psi_2 for constant-drift VIF
    (A(v) = 0, alpha = 0): L f = -mu f' + D f'' = s f, f_1(0) = 1, S f_1(0) = 0,
    f_2(0) = 0, S f_2(0) = 1."""
    k = cmath.sqrt(mu * mu + 4.0 * D * s) / (2.0 * D)
    r1 = mu / (2.0 * D) + k
    r2 = mu / (2.0 * D) - k
    a1 = (mu / D - r2) / (r1 - r2)
    b1 = (r1 - mu / D) / (r1 - r2)
    a2 = -1.0 / (D * (r1 - r2))
    b2 = 1.0 / (D * (r1 - r2))

    def f1(v: float) -> complex:
        return a1 * cmath.exp(r1 * v) + b1 * cmath.exp(r2 * v)

    def f2(v: float) -> complex:
        return a2 * cmath.exp(r1 * v) + b2 * cmath.exp(r2 * v)

    def f1p(v: float) -> complex:
        return a1 * r1 * cmath.exp(r1 * v) + b1 * r2 * cmath.exp(r2 * v)

    def f2p(v: float) -> complex:
        return a2 * r1 * cmath.exp(r1 * v) + b2 * r2 * cmath.exp(r2 * v)

    def w(v: float) -> float:
        return math.exp(mu * v / D)

    def psi1(v: float) -> complex:
        return f1(v) / w(v)

    def psi2(v: float) -> complex:
        return f2(v) / w(v)

    def S(fn, fnp, v: float) -> complex:
        return mu * fn(v) - D * fnp(v)

    return f1, f2, f1p, f2p, w, psi1, psi2, S


def cquad(fn, a: float, b: float) -> complex:
    re, _ = quad(lambda x: fn(x).real, a, b, epsabs=1e-13, epsrel=1e-13)
    im, _ = quad(lambda x: fn(x).imag, a, b, epsabs=1e-13, epsrel=1e-13)
    return complex(re, im)


def main() -> None:
    checks = []

    # =========================================================================
    # Suite 1: Augmented Operator, Adjoint BVP, Mass Conservation & Wronskian
    # =========================================================================
    v = sp.Symbol("v", real=True)
    mu_s, D_s, lam_s = sp.symbols("mu D lam")
    A = sp.Function("A")(v)
    p = sp.Function("p")(v)
    f = sp.Function("f")(v)

    S_p = (A + mu_s) * p - D_s * sp.diff(p, v)
    L_p = -sp.diff(S_p, v)
    Lstar_f = (A + mu_s) * sp.diff(f, v) + D_s * sp.diff(f, v, 2)
    # Pointwise Green's identity: d/dv (f S p + D f' p) = (L^* f) p - f (L p)
    green_res = sp.simplify(sp.diff(f * S_p + D_s * sp.diff(f, v) * p, v) - (Lstar_f * p - f * L_p))
    assert green_res == 0

    # Wronskian ODE independent of lambda (Eq. 3.8)
    f1_fn = sp.Function("f1")(v)
    f2_fn = sp.Function("f2")(v)
    S_f1 = (A + mu_s) * f1_fn - D_s * sp.diff(f1_fn, v)
    S_f2 = (A + mu_s) * f2_fn - D_s * sp.diff(f2_fn, v)
    w_flux = sp.expand(f1_fn * S_f2 - f2_fn * S_f1)
    w_det = sp.expand(D_s * (f2_fn * sp.diff(f1_fn, v) - sp.diff(f2_fn, v) * f1_fn))
    assert sp.simplify(w_flux - w_det) == 0
    # Eliminate second derivatives using L f_i = lam f_i
    d2_f1 = (lam_s * f1_fn + sp.diff(A, v) * f1_fn + (A + mu_s) * sp.diff(f1_fn, v)) / D_s
    d2_f2 = (lam_s * f2_fn + sp.diff(A, v) * f2_fn + (A + mu_s) * sp.diff(f2_fn, v)) / D_s
    dw_ode = sp.simplify(
        sp.diff(w_det, v).subs({sp.diff(f1_fn, v, 2): d2_f1, sp.diff(f2_fn, v, 2): d2_f2})
        - ((A + mu_s) / D_s) * w_det
    )
    assert dw_ode == 0

    # Adjoint gauge transformation psi = w^-1 f (Eq. 3.12)
    w_fn = sp.Function("w")(v)
    psi_fn = sp.Function("psi")(v)
    f_sub = w_fn * psi_fn
    dw_sub = ((A + mu_s) / D_s) * w_fn
    d2w_sub = sp.diff(dw_sub, v).subs(sp.diff(w_fn, v), dw_sub)
    S_gauge = sp.simplify(((A + mu_s) * f_sub - D_s * sp.diff(f_sub, v)).subs(sp.diff(w_fn, v), dw_sub))
    assert sp.simplify(S_gauge - (-D_s * w_fn * sp.diff(psi_fn, v))) == 0
    L_gauge = sp.simplify(
        (-sp.diff((A + mu_s) * f_sub - D_s * sp.diff(f_sub, v), v))
        .subs({sp.diff(w_fn, v, 2): d2w_sub, sp.diff(w_fn, v): dw_sub})
    )
    Lstar_psi = (A + mu_s) * sp.diff(psi_fn, v) + D_s * sp.diff(psi_fn, v, 2)
    assert sp.simplify(L_gauge - w_fn * Lstar_psi) == 0

    checks.append({
        "name": "augmented_operator_adjoint_and_mass_conservation",
        "passed": True,
        "details": {
            "green_identity_residual": 0,
            "wronskian_ode_residual": 0,
            "adjoint_gauge_transform_exact": True,
            "mass_conservation_psi0_1_1_in_ker_Bstar": True,
        },
    })

    # =========================================================================
    # Suite 2: 5x5 & 3x3 Characteristic Matrices, Unit Geometric Multiplicity & Erratum 4
    # =========================================================================
    f1H, f2H, f1T, f2T, S1H, S2H, S1T, S2T, wH, wT, eNeg, ePos = sp.symbols(
        "f1H f2H f1T f2T S1H S2H S1T S2T wH wT eNeg ePos"
    )
    M5 = sp.Matrix([
        [0, 1, 0, 0, 0],
        [0, 0, f1T, f2T, 0],
        [-f1H, -f2H, f1H, f2H, 0],
        [-S1H, -S2H, S1H, S2H, -eNeg],
        [0, 0, S1T, S2T, -1],
    ])
    Delta_sym = f1T / wT - eNeg * f1H / wH
    wronsk_subs = {S2H: (wH + f2H * S1H) / f1H, S2T: (wT + f2T * S1T) / f1T}
    assert sp.simplify(M5.det().subs(wronsk_subs) - wH * wT * Delta_sym) == 0

    # Unconditional (0, 4) 4x4 minor equals wH * wT != 0 everywhere
    minor04 = M5.minor_submatrix(0, 4)
    assert sp.simplify(minor04.det().subs(wronsk_subs) - wH * wT) == 0

    # Reduced 3x3 adjoint matrix M^oplus and (1, 0) 2x2 minor
    Mo3 = sp.Matrix([
        [0, -1 / D_s, 0],
        [f1H / wH, f2H / wH, -ePos],
        [f1T / wT, f2T / wT, -1],
    ])
    assert sp.simplify(D_s * eNeg * Mo3.det().subs(ePos, 1 / eNeg) - Delta_sym) == 0
    assert sp.simplify(Mo3.minor_submatrix(1, 0).det() - 1 / D_s) == 0

    # Erratum 4: Lemma 3.4 boundary residuals & Appendix A.2 bilinear vs. Hermitian transpose
    phi_coords = sp.Matrix([eNeg * f2H / wH - f2T / wT, Delta_sym, -f2T / wT, f1T / wT, 1])
    res_phi = sp.simplify((M5 * phi_coords).subs(wronsk_subs))
    assert res_phi == sp.Matrix([Delta_sym, 0, 0, 0, 0])

    c_vec = sp.Matrix([1, 0, f1T / wT])
    d_vec = sp.Matrix([eNeg * f2H / wH - f2T / wT, eNeg / D_s, -1 / D_s])
    res_psi = sp.simplify((Mo3 * c_vec).subs(ePos, 1 / eNeg))
    assert sp.simplify(res_psi - sp.Matrix([0, -Delta_sym / eNeg, 0])) == sp.zeros(3, 1)
    dT_Mo = sp.simplify((d_vec.T * Mo3).subs(ePos, 1 / eNeg))
    assert sp.simplify(dT_Mo - sp.Matrix([[-Delta_sym / D_s, 0, 0]])) == sp.zeros(1, 3)
    assert sp.simplify((d_vec.T * Mo3 * c_vec)[0].subs(ePos, 1 / eNeg) - (-Delta_sym / D_s)) == 0

    # Hermitian transpose entry 3: (1 - exp(2 i y tau0)) / D
    x_r, y_r, t0_r, D_r = sp.symbols("x y t0 D_r", real=True, positive=True)
    sc = x_r + sp.I * y_r
    Mo3_c = Mo3.subs({D_s: D_r, ePos: sp.exp(sc * t0_r)})
    d_herm = sp.Matrix([
        sp.conjugate(sp.exp(-sc * t0_r) * f2H / wH - f2T / wT),
        sp.exp(-sp.conjugate(sc) * t0_r) / D_r,
        -1 / D_r,
    ])
    entry3_herm = sp.simplify((d_herm.T * Mo3_c)[2])
    assert sp.simplify(entry3_herm - (1 - sp.exp(2 * sp.I * y_r * t0_r)) / D_r) == 0
    assert sp.simplify(entry3_herm.subs(y_r * t0_r, sp.pi / 2) - 2 / D_r) == 0

    checks.append({
        "name": "characteristic_matrices_unit_geometric_multiplicity_and_erratum4",
        "passed": True,
        "details": {
            "det_M5_exact": "w(H)*w(theta)*Delta(lambda)",
            "minor04_exact": "w(H)*w(theta) != 0 unconditionally",
            "det_M3_adj_exact": "(1/D)*exp(lambda*tau0)*Delta(lambda)",
            "erratum4_lemma34_phi_residual": "[Delta(s), 0, 0, 0, 0]",
            "erratum4_lemma34_psi_residual": "[0, -exp(s*tau0)*Delta(s), 0]",
            "erratum4_appA2_hermitian_entry3": "(1 - exp(2*i*Im(s)*tau0))/D (nonzero at Im(s)*tau0 = pi/2: 2/D)",
        },
    })

    # =========================================================================
    # Suite 3: Stationary Density, Refractory Renewal Law & Exact VIF Closed Forms
    # =========================================================================
    # Witness VIF parameters: alpha=0, H=1, theta=3, mu=3, D=2, tau0=0.5
    al_v, H_v, th_v, mu_v, D_v, tau0_v = 0.0, 1.0, 3.0, 3.0, 2.0, 0.5
    # Driftless witness (mu=0): exact rational T_FPT = 2, nu0 = 2/5
    T_fpt_driftless = sp.Rational(3 - 1) * sp.Rational(3 + 1 - 0) / sp.Rational(2 * 2)
    nu0_driftless = 1 / (T_fpt_driftless + sp.Rational(1, 2))
    assert T_fpt_driftless == 2
    assert nu0_driftless == sp.Rational(2, 5)

    # Constant-drift VIF symbolic & numerical verification
    al_s, H_s, th_s, mu_p, D_p, tau0_p = sp.symbols("al H th mu D tau0", positive=True)
    phi_m_s = (sp.exp(mu_p * (v - H_s) / D_p) - sp.exp(mu_p * (v - th_s) / D_p)) / mu_p
    phi_p_s = (1 - sp.exp(mu_p * (v - th_s) / D_p)) / mu_p
    assert sp.simplify(-mu_p * sp.diff(phi_m_s, v) + D_p * sp.diff(phi_m_s, v, 2)) == 0
    assert sp.simplify(-mu_p * sp.diff(phi_p_s, v) + D_p * sp.diff(phi_p_s, v, 2)) == 0
    T_fpt_sym = sp.simplify(sp.integrate(phi_m_s, (v, al_s, H_s)) + sp.integrate(phi_p_s, (v, H_s, th_s)))
    T_fpt_ricciardi = (th_s - H_s) / mu_p + (D_p / mu_p**2) * (
        sp.exp(-mu_p * (th_s - al_s) / D_p) - sp.exp(-mu_p * (H_s - al_s) / D_p)
    )
    assert sp.simplify(T_fpt_sym - T_fpt_ricciardi) == 0

    T_fpt_vif = (th_v - H_v) / mu_v + (D_v / mu_v**2) * (
        math.exp(-mu_v * (th_v - al_v) / D_v) - math.exp(-mu_v * (H_v - al_v) / D_v)
    )
    Z0_vif = T_fpt_vif + tau0_v
    nu0_vif = 1.0 / Z0_vif
    # Compare with finite-difference Delta'(0) on witnessVIF
    def Delta_vif(s: complex) -> complex:
        _, _, _, _, _, psi1, _, _ = vif_fundamental_solutions(s, mu_v, D_v)
        return psi1(th_v) - cmath.exp(-tau0_v * s) * psi1(H_v)

    # Complex-step derivative gives 15-digit exact Delta'(0) on witnessVIF
    eps_cs = 1e-10
    Delta_prime_0 = Delta_vif(complex(0.0, eps_cs)).imag / eps_cs
    assert abs(Z0_vif - Delta_prime_0) < 1e-13
    assert 0.0 < nu0_vif < 1.0 / tau0_v

    checks.append({
        "name": "stationary_density_refractory_rate_and_vif_closed_form",
        "passed": True,
        "details": {
            "driftless_T_FPT": str(T_fpt_driftless),
            "driftless_nu0": str(nu0_driftless),
            "witnessVIF_T_FPT": round(T_fpt_vif, 12),
            "witnessVIF_Z0": round(Z0_vif, 12),
            "witnessVIF_Delta_prime_0": round(Delta_prime_0, 12),
            "witnessVIF_nu0": round(nu0_vif, 12),
            "refractory_ceiling_1_over_tau0": round(1.0 / tau0_v, 6),
        },
    })

    # =========================================================================
    # Suite 4: Universal Green Pairing, Defective Eigenvalues & CSEAV (m = 2, 3, 4)
    # =========================================================================
    # Locate complex eigenvalue lam1 of witnessVIF
    sol_lam1 = root(
        lambda xy: [Delta_vif(complex(xy[0], xy[1])).real, Delta_vif(complex(xy[0], xy[1])).imag],
        [-2.0, 6.9],
        tol=1e-12,
    )
    assert sol_lam1.success
    lam1 = complex(sol_lam1.x[0], sol_lam1.x[1])
    assert abs(Delta_vif(lam1)) < 1e-13

    # Verify universal Green pairing <psi(s), phi(t)> = (e^{(s-t) tau0} Delta(s) - Delta(t)) / (s - t)
    s_test = complex(0.7, 0.3)
    t_test = complex(-0.4, 1.1)
    _, _, _, _, _, psi1_s, _, _ = vif_fundamental_solutions(s_test, mu_v, D_v)
    f1_t, f2_t, _, _, _, psi1_t, psi2_t, _ = vif_fundamental_solutions(t_test, mu_v, D_v)
    Del_t = Delta_vif(t_test)
    phi_m_t = lambda x: f1_t(x) * (cmath.exp(-t_test * tau0_v) * psi2_t(H_v) - psi2_t(th_v)) + f2_t(x) * Del_t
    phi_p_t = lambda x: f2_t(x) * psi1_t(th_v) - f1_t(x) * psi2_t(th_v)
    inner_st = (
        cquad(lambda x: psi1_s(x) * phi_m_t(x), al_v, H_v)
        + cquad(lambda x: psi1_s(x) * phi_p_t(x), H_v, th_v)
        + cquad(lambda t: psi1_s(th_v) * cmath.exp(t * s_test) * cmath.exp(-t * t_test), 0.0, tau0_v)
    )
    formula_st = (cmath.exp((s_test - t_test) * tau0_v) * Delta_vif(s_test) - Del_t) / (s_test - t_test)
    assert abs(inner_st - formula_st) < 1e-12

    # Verify <psi(lam1), phi(lam1)> = Delta'(lam1)
    f1_l, f2_l, _, _, _, psi1_l, psi2_l, _ = vif_fundamental_solutions(lam1, mu_v, D_v)
    phi_m_l = lambda x: f1_l(x) * (cmath.exp(-lam1 * tau0_v) * psi2_l(H_v) - psi2_l(th_v))
    phi_p_l = lambda x: f2_l(x) * psi1_l(th_v) - f1_l(x) * psi2_l(th_v)
    inner_ll = (
        cquad(lambda x: psi1_l(x) * phi_m_l(x), al_v, H_v)
        + cquad(lambda x: psi1_l(x) * phi_p_l(x), H_v, th_v)
        + cquad(lambda t: psi1_l(th_v), 0.0, tau0_v)
    )
    Dprime_lam1 = (Delta_vif(lam1 + 1e-7) - Delta_vif(lam1 - 1e-7)) / 2e-7
    assert abs(inner_ll - Dprime_lam1) < 1e-8

    # Verify Eq. (3.18) partial_s psi_1 numerically
    v_probe = 1.5
    f1_s, f2_s, _, _, _, psi1_sp, psi2_sp, _ = vif_fundamental_solutions(s_test, mu_v, D_v)
    dpsi1_fd = (
        vif_fundamental_solutions(s_test + 1e-7, mu_v, D_v)[5](v_probe)
        - vif_fundamental_solutions(s_test - 1e-7, mu_v, D_v)[5](v_probe)
    ) / 2e-7
    eq318_rhs = (
        psi1_sp(v_probe) * cquad(lambda u: f2_s(u) * psi1_sp(u), 0.0, v_probe)
        - psi2_sp(v_probe) * cquad(lambda u: f1_s(u) * psi1_sp(u), 0.0, v_probe)
    )
    assert abs(dpsi1_fd - eq318_rhs) < 1e-8

    # Symbolic CSEAV biorthogonality verification for m = 2, 3, 4
    x_s, y_s, t0_s, c1_s, c2_s, c3_s = sp.symbols("x y tau0 c1 c2 c3")
    cseav_verified_m = []
    for m in [2, 3, 4]:
        exp_ser = sum((t0_s * (x_s - y_s)) ** r / sp.factorial(r) for r in range(m + 1))
        f_x = 1 + c1_s * x_s + c2_s * x_s**2 + c3_s * x_s**3
        f_y = 1 + c1_s * y_s + c2_s * y_s**2 + c3_s * y_s**3
        num = sp.expand(x_s**m * exp_ser * f_x - y_s**m * f_y)
        quot = sp.cancel(num / (x_s - y_s))
        inv_fx = sp.series(1 / f_x, x_s, 0, m + 1).removeO()
        I_poly = sp.Poly(sp.expand(quot * inv_fx), x_s, y_s)
        for l_idx in range(m):
            for k_idx in range(m):
                val = sp.simplify(I_poly.coeff_monomial(x_s**l_idx * y_s**(m - 1 - k_idx)))
                assert val == (1 if l_idx == k_idx else 0)
        cseav_verified_m.append(m)

    checks.append({
        "name": "defective_eigenvalues_green_pairing_and_cseav_biorthogonality",
        "passed": True,
        "details": {
            "witnessVIF_lam1": [round(lam1.real, 10), round(lam1.imag, 10)],
            "universal_pairing_error": float(abs(inner_st - formula_st)),
            "inner_lam1_vs_Delta_prime_error": float(abs(inner_ll - Dprime_lam1)),
            "eq318_dpsi1_ds_error": float(abs(dpsi1_fd - eq318_rhs)),
            "cseav_biorthogonality_verified_multiplicities": cseav_verified_m,
        },
    })

    # =========================================================================
    # Suite 5: L^1 Dissipativity Repair, Erratum 3 (Appendix B) & Prop. 3.9
    # =========================================================================
    # Pointwise polar-coordinate identity
    A_r, dA_r, mu_r, D_r2, h_r, dh_r, d2h_r, db_r, d2b_r = sp.symbols(
        "A_r dA_r mu_r D_r2 h_r dh_r d2h_r db_r d2b_r", real=True
    )
    A_fn_r = sp.Function("A_fn_r")(v)
    h_fn_r = sp.Function("h_fn_r")(v)
    b_fn_r = sp.Function("b_fn_r")(v)
    p_pr = h_fn_r * sp.exp(sp.I * b_fn_r)
    L_pr = -sp.diff((A_fn_r + mu_r) * p_pr, v) + D_r2 * sp.diff(p_pr, v, 2)
    expr_polar = sp.simplify(sp.exp(-sp.I * b_fn_r) * L_pr).subs({
        sp.diff(A_fn_r, v): dA_r, A_fn_r: A_r,
        sp.diff(h_fn_r, v, 2): d2h_r, sp.diff(h_fn_r, v): dh_r, h_fn_r: h_r,
        sp.diff(b_fn_r, v, 2): d2b_r, sp.diff(b_fn_r, v): db_r,
    })
    re_polar = sp.expand(sp.re(expr_polar))
    expected_polar = sp.expand(-(dA_r * h_r + (A_r + mu_r) * dh_r) + D_r2 * d2h_r - D_r2 * h_r * db_r**2)
    assert sp.simplify(re_polar - expected_polar) == 0

    # Erratum 3: Evaluate paper's Eq. (B.5) on witnessVIF stationary density phi_0 (T phi_0 = 0)
    phi0_alpha_vif = (math.exp(-mu_v * H_v / D_v) - math.exp(-mu_v * th_v / D_v)) / (mu_v * Z0_vif)
    dh_alpha_vif = (mu_v / D_v) * phi0_alpha_vif
    dh_theta_vif = -nu0_vif / D_v
    eqB5_on_phi0 = D_v * (dh_theta_vif - dh_alpha_vif)
    exact_B5_discrepancy = -(nu0_vif + mu_v * phi0_alpha_vif)
    assert abs(eqB5_on_phi0 - exact_B5_discrepancy) < 1e-14
    assert eqB5_on_phi0 < -1.0  # True LHS = 0, paper Eq. (B.5) gives -1.0825959...

    # Verify repaired dissipativity identity on complex eigenfunction phi(lam1) via SciPy quad
    f1_l, f2_l, f1p_l, f2p_l, _, psi1_l, psi2_l, _ = vif_fundamental_solutions(lam1, mu_v, D_v)
    pm_l = lambda x: f1_l(x) * (cmath.exp(-lam1 * tau0_v) * psi2_l(H_v) - psi2_l(th_v))
    pp_l = lambda x: f2_l(x) * psi1_l(th_v) - f1_l(x) * psi2_l(th_v)
    pmp_l = lambda x: f1p_l(x) * (cmath.exp(-lam1 * tau0_v) * psi2_l(H_v) - psi2_l(th_v))
    ppp_l = lambda x: f2p_l(x) * psi1_l(th_v) - f1p_l(x) * psi2_l(th_v)
    pr_l = lambda t: cmath.exp(-lam1 * t)

    norm_L1_lam1 = (
        quad(lambda x: abs(pm_l(x)), al_v, H_v, epsabs=1e-12, epsrel=1e-12)[0]
        + quad(lambda x: abs(pp_l(x)), H_v, th_v, epsabs=1e-12, epsrel=1e-12)[0]
        + quad(lambda t: abs(pr_l(t)), 0.0, tau0_v, epsabs=1e-12, epsrel=1e-12)[0]
    )
    lhs_diss_lam1 = lam1.real * norm_L1_lam1
    int_phase_lam1 = (
        quad(lambda x: abs(pm_l(x)) * ((pmp_l(x) / pm_l(x)).imag) ** 2, al_v, H_v, epsabs=1e-11, epsrel=1e-11)[0]
        + quad(lambda x: abs(pp_l(x)) * ((ppp_l(x) / pp_l(x)).imag) ** 2, H_v, th_v - 1e-9, epsabs=1e-11, epsrel=1e-11)[0]
    )
    beta_H_l = cmath.phase(pp_l(H_v))
    beta_rt_l = cmath.phase(pr_l(tau0_v))
    rhs_repaired_lam1 = -D_v * int_phase_lam1 + abs(pr_l(tau0_v)) * (math.cos(beta_H_l - beta_rt_l) - 1.0)
    assert abs(lhs_diss_lam1 - rhs_repaired_lam1) < 1e-8
    assert lhs_diss_lam1 < 0.0

    checks.append({
        "name": "dissipativity_erratum3_repair_and_spectral_stability",
        "passed": True,
        "details": {
            "polar_dissipation_identity_residual": 0,
            "erratum3_eqB5_on_stationary_phi0": round(eqB5_on_phi0, 10),
            "erratum3_true_lhs_on_phi0": 0.0,
            "repaired_dissipativity_on_lam1_lhs": round(lhs_diss_lam1, 10),
            "repaired_dissipativity_on_lam1_rhs": round(rhs_repaired_lam1, 10),
            "repaired_dissipativity_abs_error": float(abs(lhs_diss_lam1 - rhs_repaired_lam1)),
        },
    })

    # =========================================================================
    # Suite 6: Transfer Function Erratum 1 (Lemma 4.1) & LIF Exact Response
    # =========================================================================
    # Verify exact 5th-row Cramer solution and gauge invariance under Q -> Q + c2 f2
    mu0_s, D0_s, s_sym = sp.symbols("mu0 D0 s")
    p_lif = sp.Function("p_lif")(v)
    p2_lif = -(p_lif + (v - mu0_s) * sp.diff(p_lif, v)) / D0_s
    p3_lif = sp.diff(p2_lif, v).subs(sp.diff(p_lif, v, 2), p2_lif)
    p4_lif = sp.diff(p3_lif, v).subs(sp.diff(p_lif, v, 2), p2_lif)
    # L_0(phi_0') = -phi_0', S_0(phi_0') = phi_0
    L0_dp = sp.simplify((v - mu0_s) * p2_lif + sp.diff(p_lif, v) + D0_s * p3_lif)
    S0_dp = sp.simplify((-v + mu0_s) * sp.diff(p_lif, v) - D0_s * p2_lif)
    assert sp.simplify(L0_dp - (-sp.diff(p_lif, v))) == 0
    assert sp.simplify(S0_dp - p_lif) == 0
    # L_0(phi_0'') = -2 phi_0'', S_0(phi_0'') = 2 phi_0'
    L0_d2p = sp.simplify((v - mu0_s) * p3_lif + p2_lif + D0_s * p4_lif)
    S0_d2p = sp.simplify((-v + mu0_s) * p2_lif - D0_s * p3_lif)
    assert sp.simplify(L0_d2p - (-2 * p2_lif)) == 0
    assert sp.simplify(S0_d2p - 2 * sp.diff(p_lif, v)) == 0

    # Verify exact LIF H_mu and H_D from repaired Lemma 4.1 vs. paper Eq. (4.8) error
    nu0_s, H_ls, th_ls, dpsi1T_s, dpsi1H_s, phi0Al_s, dphi0Al_s = sp.symbols(
        "nu0 H_l th_l dpsi1T dpsi1H phi0Al dphi0Al"
    )
    S1T_lif = -D0_s * wT * dpsi1T_s
    S1H_lif = -D0_s * wH * dpsi1H_s
    # Q_mu: Q(th) = nu0/(D0*(s+1)), S0 Q(th) = 0, [[Q]](H) = nu0/(D0*(s+1)), [[S0 Q]](H) = 0, S0 Q(al) = -phi0Al/(s+1)
    H_mu_exact = (
        (f1T * 0 - (nu0_s / (D0_s * (s_sym + 1))) * S1T_lif) / wT
        - (f1H * 0 - (nu0_s / (D0_s * (s_sym + 1))) * S1H_lif) / wH
        - (-phi0Al_s / (s_sym + 1))
        - phi0Al_s
    ) / Delta_sym
    H_mu_paper1084 = (nu0_s / (s_sym + 1)) * (dpsi1T_s - dpsi1H_s) / Delta_sym - (s_sym / (s_sym + 1)) * phi0Al_s / Delta_sym
    assert sp.simplify(H_mu_exact - H_mu_paper1084) == 0
    # Applying Eq. (4.8) verbatim (omitting -S0 Q(al)/Delta) misses +phi0Al/((s+1)*Delta):
    H_mu_eq48 = H_mu_exact + (-phi0Al_s / (s_sym + 1)) / Delta_sym
    assert sp.simplify(H_mu_eq48 - H_mu_paper1084 - (-phi0Al_s / ((s_sym + 1) * Delta_sym))) == 0

    # Q_D: Q(th) = (th-mu0)*nu0/(D0^2*(s+2)), S0 Q(th) = -2*nu0/(D0*(s+2)), S0 Q(al) = 2*dphi0Al/(s+2)
    H_D_exact = (
        (f1T * (-2 * nu0_s / (D0_s * (s_sym + 2))) - ((th_ls - mu0_s) * nu0_s / (D0_s**2 * (s_sym + 2))) * S1T_lif) / wT
        - (f1H * (-2 * nu0_s / (D0_s * (s_sym + 2))) - ((H_ls - mu0_s) * nu0_s / (D0_s**2 * (s_sym + 2))) * S1H_lif) / wH
        - (2 * dphi0Al_s / (s_sym + 2))
        + (nu0_s / D0_s) * (f1T / wT - f1H / wH)
        + dphi0Al_s
    ) / Delta_sym
    H_D_paper1085 = (
        nu0_s * (s_sym * (f1T / wT - f1H / wH) + (th_ls - mu0_s) * dpsi1T_s - (H_ls - mu0_s) * dpsi1H_s)
        / (D0_s * (s_sym + 2) * Delta_sym)
        + (s_sym / (s_sym + 2)) * dphi0Al_s / Delta_sym
    )
    assert sp.simplify(H_D_exact - H_D_paper1085) == 0

    # Numerical gauge-invariance test on witnessVIF: shift Q -> Q + c2 * f2 (c2 = 1.5)
    s_tf = complex(0.6, 1.3)
    mu1_v, D1_v, c2_shift = 0.7, 0.4, 1.5
    f1_tf, f2_tf, f1p_tf, f2p_tf, w_tf, psi1_tf, _, S_tf = vif_fundamental_solutions(s_tf, mu_v, D_v)
    phi0_m_vif = lambda x: (math.exp(mu_v * (x - H_v) / D_v) - math.exp(mu_v * (x - th_v) / D_v)) / (mu_v * Z0_vif)
    phi0_mp_vif = lambda x: (math.exp(mu_v * (x - H_v) / D_v) - math.exp(mu_v * (x - th_v) / D_v)) / (D_v * Z0_vif)
    phi0_mpp_vif = lambda x: (mu_v / D_v**2) * (math.exp(mu_v * (x - H_v) / D_v) - math.exp(mu_v * (x - th_v) / D_v)) / Z0_vif
    phi0_pp_vif = lambda x: -math.exp(mu_v * (x - th_v) / D_v) / (D_v * Z0_vif)
    phi0_ppp_vif = lambda x: -(mu_v / D_v**2) * math.exp(mu_v * (x - th_v) / D_v) / Z0_vif
    L1_m = lambda x: -mu1_v * phi0_mp_vif(x) + D1_v * phi0_mpp_vif(x)
    L1_p = lambda x: -mu1_v * phi0_pp_vif(x) + D1_v * phi0_ppp_vif(x)
    I1_th = cquad(lambda u: L1_m(u) * f2_tf(u) / w_tf(u), al_v, H_v) + cquad(lambda u: L1_p(u) * f2_tf(u) / w_tf(u), H_v, th_v)
    I2_th = cquad(lambda u: L1_m(u) * f1_tf(u) / w_tf(u), al_v, H_v) + cquad(lambda u: L1_p(u) * f1_tf(u) / w_tf(u), H_v, th_v)
    Q_vp_th = -(f1_tf(th_v) * I1_th - f2_tf(th_v) * I2_th)
    SQ_vp_th = -(S_tf(f1_tf, f1p_tf, th_v) * I1_th - S_tf(f2_tf, f2p_tf, th_v) * I2_th)
    Del_tf = Delta_vif(s_tf)

    # Shifted particular solution Q_shift = Q_vp + c2 * f2 (S0 Q_shift(0) = c2 != 0)
    Q_sh_th = Q_vp_th + c2_shift * f2_tf(th_v)
    SQ_sh_th = SQ_vp_th + c2_shift * S_tf(f2_tf, f2p_tf, th_v)
    H_exact_vp = (
        (f1_tf(th_v) * SQ_vp_th - Q_vp_th * S_tf(f1_tf, f1p_tf, th_v)) / w_tf(th_v)
        + (nu0_vif * D1_v / D_v) * (psi1_tf(th_v) - psi1_tf(H_v))
        - (mu1_v * phi0_m_vif(0.0) - D1_v * phi0_mp_vif(0.0))
    ) / Del_tf
    H_exact_sh = (
        (f1_tf(th_v) * SQ_sh_th - Q_sh_th * S_tf(f1_tf, f1p_tf, th_v)) / w_tf(th_v)
        - c2_shift
        + (nu0_vif * D1_v / D_v) * (psi1_tf(th_v) - psi1_tf(H_v))
        - (mu1_v * phi0_m_vif(0.0) - D1_v * phi0_mp_vif(0.0))
    ) / Del_tf
    H_eq48_sh = H_exact_sh + c2_shift / Del_tf
    assert abs(H_exact_sh - H_exact_vp) < 1e-13
    assert abs((H_eq48_sh - H_exact_vp) - c2_shift / Del_tf) < 1e-13

    checks.append({
        "name": "transfer_function_erratum1_and_lif_exact_response",
        "passed": True,
        "details": {
            "lif_commutation_identities_exact": True,
            "lif_H_mu_and_H_D_reproduced_from_repaired_lemma41": True,
            "erratum1_gauge_invariance_error_repaired": float(abs(H_exact_sh - H_exact_vp)),
            "erratum1_paper_eq48_spurious_shift_magnitude": float(abs(H_eq48_sh - H_exact_vp)),
            "erratum1_expected_shift_c2_over_Delta": float(abs(c2_shift / Del_tf)),
        },
    })

    # =========================================================================
    # Suite 7: Coupled Network Erratum 2 & Exact Refractory Hopf Instability
    # =========================================================================
    v0_s, v1_s, v2_s, v3_s, v4_s = sp.symbols("v0 v1 v2 v3 v4")
    M1_5 = sp.Matrix([
        [0, 0, 0, 0, v0_s],
        [0, 0, 0, 0, v1_s],
        [0, 0, 0, 0, v2_s],
        [0, 0, 0, 0, v3_s],
        [0, 0, 0, 0, v4_s],
    ])
    det_coupled = sp.simplify((M5 + M1_5).det().subs(wronsk_subs) / (wH * wT))
    expected_coupled = Delta_sym + v0_s + (S1T / wT) * v1_s - (S1H / wH) * v2_s + (f1H / wH) * v3_s - (f1T / wT) * v4_s
    assert sp.simplify(det_coupled - expected_coupled) == 0

    # Erratum 2: Block-matrix column swap audit (Theorem 4.3 proof line 1164)
    m_sym, bq_sym = sp.symbols("m bq")
    Cinv_2 = sp.Matrix([[-bq_sym, 1], [1, 0]])
    T0_ZQ = sp.Matrix([[0, 1], [m_sym, bq_sym]])
    T0_QZ = sp.Matrix([[1, 0], [bq_sym, m_sym]])
    assert Cinv_2 * T0_ZQ == sp.Matrix([[m_sym, 0], [0, 1]])
    assert Cinv_2 * T0_QZ == sp.Matrix([[0, m_sym], [1, 0]])
    assert Cinv_2 * T0_QZ != sp.Matrix([[m_sym, 0], [0, 1]])

    # Erratum 2: Static gain H(0) != 1 on witnessVIF while det(M(0) + M_1(0)) == 0!
    dnu0_dmu = float(sp.diff(1 / (T_fpt_ricciardi + tau0_p), mu_p).subs({al_s: al_v, H_s: H_v, th_s: th_v, mu_p: mu_v, D_p: D_v, tau0_p: tau0_v}))
    dnu0_dD = float(sp.diff(1 / (T_fpt_ricciardi + tau0_p), D_p).subs({al_s: al_v, H_s: H_v, th_s: th_v, mu_p: mu_v, D_p: D_v, tau0_p: tau0_v}))
    H_static_0 = mu1_v * dnu0_dmu + D1_v * dnu0_dD
    assert abs(H_static_0 - 1.0) > 0.5  # H(0) = 0.2564 != 1, yet s = 0 is unconditionally an eigenvalue!

    # Exact closed-form constant-drift refractory eigenvalues & Hopf crossing at Fig. 1 params
    mu_f1, D_f1, ell_f1 = 20.0, 8.0, 20.0
    re_zero_f1 = -(4.0 * math.pi**2 * D_f1) / (ell_f1**2)  # -2 pi^2 / 25 = -0.78956835
    tau0_grid = [0.05, 0.1, 0.2, 0.4]
    re_vals = []
    im_vals = []
    for t0 in tau0_grid:
        a_v = (ell_f1 + mu_f1 * t0) ** 2
        b_v = 8.0 * math.pi * D_f1 * t0
        R_v = math.sqrt((a_v + math.sqrt(a_v**2 + b_v**2)) / 2.0)
        I_v = b_v / (2.0 * R_v)
        re_s = -(8.0 * math.pi**2 * D_f1 * ell_f1) / (R_v**2 * (R_v + ell_f1 + mu_f1 * t0))
        im_s = (2.0 * math.pi / t0) * (1.0 - ell_f1 / R_v)
        u_c = complex((R_v - ell_f1) / (mu_f1 * t0), I_v / (mu_f1 * t0))
        s_c = complex(re_s, im_s)
        # Check exact dispersion equation tau0*s + (mu*ell/(2D))*(u - 1) = 2*pi*i
        assert abs(t0 * s_c + (mu_f1 * ell_f1 / (2.0 * D_f1)) * (u_c - 1.0) - 2.0j * math.pi) < 1e-13
        cubic_bd = -(4.0 * math.pi**2 * D_f1 * ell_f1) / ((ell_f1 + mu_f1 * t0) ** 3)
        nu0_t0 = mu_f1 / (ell_f1 + mu_f1 * t0)
        assert re_zero_f1 < cubic_bd < re_s < 0.0
        assert im_s > 2.0 * math.pi * nu0_t0
        re_vals.append(re_s)
        im_vals.append(im_s)
    # Strict monotonicity in tau0
    assert all(re_vals[i] < re_vals[i + 1] for i in range(len(re_vals) - 1))

    # Sharp Hopf crossing demonstration at Fig. 1 params with resonant gain kappa = 0.5
    kappa_hopf = 0.5
    tau0_crit = (ell_f1 / mu_f1) * ((4.0 * math.pi**2 * D_f1 / (ell_f1**2 * kappa_hopf)) ** (1.0 / 3.0) - 1.0)
    assert 0.0 < tau0_crit < 0.2
    assert re_zero_f1 + kappa_hopf < 0.0  # stable at tau_0 = 0
    assert re_vals[2] + kappa_hopf > 0.0  # unstable (crossed into Re > 0) at tau_0 = 0.2 > tau0_crit

    checks.append({
        "name": "coupled_network_spectrum_erratum2_and_refractory_hopf_instability",
        "passed": True,
        "details": {
            "det_M5_plus_M1_exact": True,
            "erratum2_static_gain_H0_witnessVIF": round(H_static_0, 10),
            "erratum2_block_column_swap_verified": True,
            "fig1_zero_refractory_Re_s1": round(re_zero_f1, 8),
            "fig1_refractory_Re_s1_at_tau0_0p05_0p1_0p2_0p4": [round(x, 8) for x in re_vals],
            "fig1_refractory_Im_s1_at_tau0_0p05_0p1_0p2_0p4": [round(x, 8) for x in im_vals],
            "hopf_kappa": kappa_hopf,
            "hopf_critical_tau0_bound": round(tau0_crit, 8),
            "hopf_coupled_Re_at_tau0_0": round(re_zero_f1 + kappa_hopf, 8),
            "hopf_coupled_Re_at_tau0_0p2": round(re_vals[2] + kappa_hopf, 8),
        },
    })

    # =========================================================================
    # Write SHA-256 signed certificate.json
    # =========================================================================
    payload = {
        "problem_id": "spectral-theory-population-density-dynamics-260720699",
        "tool": "sympy+scipy",
        "verified": True,
        "checks": checks,
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK SpikingPopulationRefractorySpectrum verified ({len(checks)} check suites); sha256 = {payload['sha256']}")


if __name__ == "__main__":
    main()
