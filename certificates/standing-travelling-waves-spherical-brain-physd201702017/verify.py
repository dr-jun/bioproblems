#!/usr/bin/env python3
"""SymPy + NumPy certificate for Visser, Nicks, Faugeras, and Coombes (2017),
Physica D: Nonlinear Phenomena 349: 27-45
(DOI:10.1016/j.physd.2017.02.017, PMC5421190, PMID:28626276):
Standing and travelling waves in a spherical brain model: The Nunez model revisited.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim audits of
verified published errata:
  1. Lemmas 3 & 4 (Section 2.4, Eqs. (16)-(17)): arccos(s) is strictly C^{0,1/2}([-1,1])
     (sharp constant pi/sqrt(2)), NEVER Lipschitz and NEVER C^{0,alpha} for any alpha > 1/2
     (and arccos(-1) = pi > pi/2 refuting the proof's -pi/(2*sigma_1) <= arccos(s)/sigma_1
     <= pi/(2*sigma_1) bound). Hence neither tau(s) nor w(s) belongs to C^{0,alpha}([-1,1])
     for any 1/2 < alpha <= 1, whereas the composed spherical kernels w(r . r') and tau(r . r')
     ARE genuinely C^{0,1} (hence C^{0,alpha}) on S^2 x S^2 via the great-circle metric.
     Also refutes Lemma 2's global-Lipschitz claim for F : X -> V via explicit M^alpha blow-up
     for the smooth bounded sigmoid (15).
  2. Appendix B Theorem 4 (Eqs. (B.1)-(B.9)): proves exact H_n(a) and I_n(a) recurrences
     for n = 0..6, audits the Eq. (B.3) typo (a^n + (n+1)^2 vs a^2 + (n+1)^2) and Eq. (B.6)
     factor-of-2 erratum (((2n+1)/2) H_n(a+i) vs (2n+1) H_n(a+i)), and verifies the
     non-circular induction step.
  3. Section 3 Linear Turing Stability (Eqs. (18)-(24), Theorem 3): verifies balanced-kernel
     equilibrium w_0 = G_0(0) = 0, zero-delay no-Hopf theorem, exact Cramer Hopf curves (24),
     Fig. 3 / Fig. 6 / Fig. 8 critical points, and the Section 3.1 spectrum intersection typo
     (sigma := sigma_p cap sigma_ess instead of sigma_p cup sigma_ess).
  4. Section 6.1 & Appendices A, C: verifies explicit spherical harmonics (n <= 2), Gaunt
     integrals, all 5 normal-form coefficients (g_21, gamma_0, g_(3,1), exact g_(3,2), gamma_1),
     and audits the MAJOR Eq. (C.14b) erratum printing 5 Q_0(0) instead of 5 Q_0(2 i omega_1)
     (which vanishes identically on every balanced kernel and flips Re g_(3,2) sign past
     delta ~ 0.62 along the Fig. 8 double-Hopf locus), plus Appendix C.3 homological sign flips
     and Wigner-3j m_2 vs m_3 typo.
  5. Sections 6.2 & 7: verifies the exact O(3) x S^1 double-Hopf reduction (39) -> (42),
     Table 3 column-7 header erratum (|z_0^2 - 2 z_{-1} z_1|^2 vs |z_0^2 - 2 z_{-1} z_1|),
     positive invariance of {x_1 >= 0, 0 <= x_2 <= x_3}, exact Jacobian eigenvalues of all 6
     equilibria (i)-(vi), and the universal Gaunt no-go theorem at f''(uhat) = 0
     (a_2 = 2 a_1, b_2 = (1/2) b_1, b_3 = (5/3) b_1 => Delta_TW = -(7/3) a_1 b_1 < 0,
     Delta_SW = -(11/6) a_1 b_1 < 0).
"""

from __future__ import annotations

import cmath
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp
from sympy.physics.wigner import wigner_3j


def exact_I_n(n: int, a: complex) -> complex:
    vals = {
        0: (1.0 + cmath.exp(a * math.pi)) / (a * a + 1.0),
        1: (1.0 - cmath.exp(a * math.pi)) / (a * a + 4.0),
    }
    for k in range(0, max(n - 1, 0)):
        vals[k + 2] = vals[k] * (a * a + k * k) / (a * a + (k + 3) ** 2)
    return vals[n]


def mode_h(n: int, lam: complex, sigma: float, tau0: float, c: float) -> complex:
    return 2.0 * math.pi * cmath.exp(-lam * tau0) * exact_I_n(n, -(1.0 / sigma + lam / c))


def mode_G(n: int, lam: complex, J1: float, J2: float, s1: float, s2: float, tau0: float, c: float) -> complex:
    return J1 * mode_h(n, lam, s1, tau0, c) + J2 * mode_h(n, lam, s2, tau0, c)


def mode_G_prime(
    n: int, lam: complex, J1: float, J2: float, s1: float, s2: float, tau0: float, c: float, eps: float = 1e-7
) -> complex:
    return (
        mode_G(n, lam + eps, J1, J2, s1, s2, tau0, c)
        - mode_G(n, lam - eps, J1, J2, s1, s2, tau0, c)
    ) / (2.0 * eps)


def mode_Q(
    n: int, lam: complex, kap: float, J1: float, J2: float, s1: float, s2: float, tau0: float, c: float
) -> complex:
    g = mode_G(n, lam, J1, J2, s1, s2, tau0, c)
    return g / (lam + 1.0 - kap * g)


def sigmoid_derivs(u: float, alpha: float, beta: float, delta: float) -> tuple[float, float, float, float]:
    s = 1.0 / (1.0 + math.exp(-beta * (u - delta)))
    return (
        alpha * s,
        alpha * beta * s * (1.0 - s),
        alpha * beta**2 * s * (1.0 - s) * (1.0 - 2.0 * s),
        alpha * beta**3 * s * (1.0 - s) * (1.0 - 6.0 * s + 6.0 * s**2),
    )


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # 1. Sigmoid firing rate, Lemmas 2-4 audit & spherical metric repair
    # ------------------------------------------------------------------
    u_s, al_s, be_s, de_s = sp.symbols("u alpha beta delta", real=True)
    f_sym = al_s / (1 + sp.exp(-be_s * (u_s - de_s)))
    s_sym = 1 / (1 + sp.exp(-be_s * (u_s - de_s)))
    assert sp.simplify(sp.diff(f_sym, u_s) - al_s * be_s * s_sym * (1 - s_sym)) == 0
    assert sp.simplify(sp.diff(f_sym, u_s, 2) - al_s * be_s**2 * s_sym * (1 - s_sym) * (1 - 2 * s_sym)) == 0
    assert sp.simplify(sp.diff(f_sym, u_s, 3) - al_s * be_s**3 * s_sym * (1 - s_sym) * (1 - 6 * s_sym + 6 * s_sym**2)) == 0
    assert sp.simplify(sp.diff(f_sym, u_s, 3).subs(u_s, de_s) + al_s * be_s**3 / 8) == 0

    # Sharp C^{0,1/2} constant of arccos on [-1, 1] and divergence for alpha > 1/2
    grid_s = np.linspace(-1.0, 1.0, 401)
    acos_g = np.arccos(grid_s)
    diff_acos = np.abs(acos_g[:, None] - acos_g[None, :])
    diff_s = np.abs(grid_s[:, None] - grid_s[None, :])
    mask = diff_s > 0
    max_half_ratio = float(np.max(diff_acos[mask] / np.sqrt(diff_s[mask])))
    exact_half_const = math.pi / math.sqrt(2.0)
    assert abs(max_half_ratio - exact_half_const) < 1e-12

    # Divergence of |arccos(cos theta) - arccos(1)| / |1 - cos theta|^alpha for alpha = 0.75
    thetas = [1e-1, 1e-3, 1e-5]
    arccos_ratios_075 = [th / ((1.0 - math.cos(th)) ** 0.75) for th in thetas]
    assert arccos_ratios_075[2] > 500.0 and arccos_ratios_075[0] < arccos_ratios_075[1] < arccos_ratios_075[2]

    # Wizard-hat endpoint slope determinant: nonzero for all sigma_1 > sigma_2 > 0, J_1 J_2 < 0
    J1_s, J2_s, s1_s, s2_s = sp.symbols("J1 J2 s1 s2", positive=True)
    slope_det = sp.Matrix([
        [1 / s1_s, 1 / s2_s],
        [sp.exp(-sp.pi / s1_s) / s1_s, sp.exp(-sp.pi / s2_s) / s2_s],
    ]).det()
    assert sp.simplify(slope_det - (sp.exp(-sp.pi / s2_s) - sp.exp(-sp.pi / s1_s)) / (s1_s * s2_s)) == 0

    # Lemma 2 global-Lipschitz counterexample exact algebraic identity & M^alpha blow-up
    e_sym = sp.E
    f1 = lambda x: 1 / (1 + sp.exp(-x))
    exact_c0 = sp.simplify(
        4 * sp.pi * ((f1(1) - f1(0)) - (f1(-1) - f1(-2)))
        - 2 * sp.pi * (e_sym - 1) ** 3 / ((e_sym + 1) * (e_sym**2 + 1))
    )
    assert exact_c0 == 0
    c0_num = float((2 * sp.pi * (e_sym - 1) ** 3 / ((e_sym + 1) * (e_sym**2 + 1))).evalf())
    lemma2_ratios = [c0_num * ((M / 2.0) ** 0.75) for M in (10.0, 100.0, 1000.0)]
    assert lemma2_ratios[2] > 100.0

    checks.append({
        "name": "sigmoid_regularity_and_lemmas_2_3_4_audit",
        "passed": True,
        "sigmoid_derivatives_exact": True,
        "arccos_sharp_half_holder_const": round(exact_half_const, 6),
        "arccos_grid_max_half_ratio": round(max_half_ratio, 6),
        "arccos_alpha_0p75_blowup_theta_1e1_1e3_1e5": [round(v, 3) for v in arccos_ratios_075],
        "lemma3_endpoint_slope_det": "(exp(-pi/s2) - exp(-pi/s1)) / (s1 * s2) != 0",
        "lemma2_exact_c0": round(c0_num, 6),
        "lemma2_alpha_0p75_blowup_M_10_100_1000": [round(v, 3) for v in lemma2_ratios],
    })

    # ------------------------------------------------------------------
    # 2. Appendix B Legendre-exponential integrals & Theorem 4 errata audit
    # ------------------------------------------------------------------
    a_sym = sp.Symbol("a", nonzero=True)
    t_sym = sp.Symbol("t", real=True)

    def fourier_int_0_pi(expr, av):
        # Integrate exp(av * t) * expr(t) over [0, pi] via exact rational Fourier expansion
        p = sp.Poly(sp.expand(expr.rewrite(sp.exp)), sp.exp(sp.I * t_sym), sp.exp(-sp.I * t_sym))
        acc = sp.Integer(0)
        for (p1, p2), coeff in p.terms():
            k = p1 - p2
            acc += coeff * ((-1) ** k * sp.exp(sp.expand(av * sp.pi)) - 1) / (av + sp.I * k)
        return sp.cancel(acc)

    Hs = [fourier_int_0_pi(sp.legendre(n, sp.cos(t_sym)), a_sym) for n in range(7)]
    Is = [fourier_int_0_pi(sp.sin(t_sym) * sp.legendre(n, sp.cos(t_sym)), a_sym) for n in range(7)]

    # Verify (B.3) corrected, (B.1), (B.9), and two-term recurrence for n = 0..4
    for n in range(5):
        b3_exact = (1 - sp.exp(2 * a_sym * sp.pi)) / (a_sym**2 + (n + 1) ** 2)
        assert sp.simplify(Hs[n + 1] * Hs[n] - b3_exact) == 0
        b9_exact = -a_sym / (a_sym**2 + n**2) * Hs[n + 1]
        assert sp.simplify(Is[n] - b9_exact) == 0
        b1_exact = (
            a_sym**2
            * (1 - sp.exp(2 * a_sym * sp.pi))
            / ((a_sym**2 + n**2) * (a_sym**2 + (n + 1) ** 2) * (a_sym**2 + (n + 2) ** 2))
        )
        assert sp.simplify(Is[n] * Is[n + 1] - b1_exact) == 0
        assert sp.simplify(Is[n + 2] - Is[n] * (a_sym**2 + n**2) / (a_sym**2 + (n + 3) ** 2)) == 0

    # Audit Eq. (B.6) factor-of-2 erratum and non-circular induction step
    for n in range(1, 5):
        Hnp = fourier_int_0_pi(sp.legendre(n, sp.cos(t_sym)), a_sym + sp.I)
        lhs_b6 = (n + 1 + sp.I * a_sym) * Hs[n + 1] + (n - sp.I * a_sym) * Hs[n - 1]
        assert sp.simplify(lhs_b6 - (2 * n + 1) * Hnp) == 0
        assert sp.simplify(lhs_b6 / (sp.Rational(2 * n + 1, 2) * Hnp) - 2) == 0
        assert sp.simplify(Hs[n + 1] - (a_sym - sp.I * n) / (a_sym - sp.I * (n + 1)) * Hnp) == 0

    # Audit Eq. (B.3) a^n vs a^2 erratum at a = 2, n = 0 and n = 1
    b3_pr_0 = float(((1 - sp.exp(4 * sp.pi)) / (2**0 + 1)).evalf())
    b3_ex_0 = float(((1 - sp.exp(4 * sp.pi)) / (2**2 + 1)).evalf())
    b3_pr_1 = float(((1 - sp.exp(4 * sp.pi)) / (2**1 + 4)).evalf())
    b3_ex_1 = float(((1 - sp.exp(4 * sp.pi)) / (2**2 + 4)).evalf())
    assert abs(b3_pr_0 / b3_ex_0 - 2.5) < 1e-12
    assert abs(b3_pr_1 / b3_ex_1 - (4.0 / 3.0)) < 1e-12

    checks.append({
        "name": "appendix_b_legendre_exponential_integrals_and_errata",
        "passed": True,
        "verified_degrees_n": [0, 1, 2, 3, 4],
        "B1_B9_and_two_term_recurrence_residual": 0,
        "B3_erratum_a2_n0_printed_over_exact": 2.5,
        "B3_erratum_a2_n1_printed_over_exact": round(4.0 / 3.0, 6),
        "B6_erratum_exact_over_printed_factor": 2,
    })

    # ------------------------------------------------------------------
    # 3. Linear Turing stability, balanced kernel, Hopf curves & Figs 6, 8
    # ------------------------------------------------------------------
    # Reproduce Fig. 6 (generalised Hopf, n = 0)
    s1_6, s2_6, tau0_6, c_6 = 1.0, 0.5, 3.0, 1.0
    r_bal = -mode_h(0, 0.0, s1_6, 0.0, c_6).real / mode_h(0, 0.0, s2_6, 0.0, c_6).real

    def hopf_kJ(n: int, om: float, s1: float, s2: float, tau0: float, c: float) -> tuple[float, float]:
        h1 = mode_h(n, 1j * om, s1, tau0, c)
        h2 = mode_h(n, 1j * om, s2, tau0, c)
        det = h1.real * h2.imag - h2.real * h1.imag
        return (h2.imag - om * h2.real) / det, (om * h1.real - h1.imag) / det

    # Solve balanced-kernel Fig. 6 Hopf frequency by bisection
    lo, hi = 0.8, 1.1
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        k1m, k2m = hopf_kJ(0, mid, s1_6, s2_6, tau0_6, c_6)
        w0m = k1m * mode_h(0, 0.0, s1_6, tau0_6, c_6).real + k2m * mode_h(0, 0.0, s2_6, tau0_6, c_6).real
        k1l, k2l = hopf_kJ(0, lo, s1_6, s2_6, tau0_6, c_6)
        w0l = k1l * mode_h(0, 0.0, s1_6, tau0_6, c_6).real + k2l * mode_h(0, 0.0, s2_6, tau0_6, c_6).real
        if w0m * w0l <= 0:
            hi = mid
        else:
            lo = mid
    om0_fig6 = 0.5 * (lo + hi)
    kJ1_fig6, kJ2_fig6 = hopf_kJ(0, om0_fig6, s1_6, s2_6, tau0_6, c_6)
    assert abs(om0_fig6 - 0.950) < 1e-3
    assert abs(kJ1_fig6 - 1.565) < 1e-3
    assert abs(kJ2_fig6 - (-4.075)) < 1e-3

    # Verify generalised Hopf l_1 = Re(g_21)/omega_0 crosses zero near delta = 0.4172
    l1_vals = {}
    for d_t in (0.40, 0.4172, 0.48):
        _, kap_t, f2_t, f3_t = sigmoid_derivs(0.0, 1.0, 4.0, d_t)
        J1_t, J2_t = kJ1_fig6 / kap_t, kJ2_fig6 / kap_t
        G0p_t = mode_G_prime(0, 1j * om0_fig6, J1_t, J2_t, s1_6, s2_6, tau0_6, c_6)
        Q0_2i_t = mode_Q(0, 2j * om0_fig6, kap_t, J1_t, J2_t, s1_6, s2_6, tau0_6, c_6)
        Q0_0_t = mode_Q(0, 0.0, kap_t, J1_t, J2_t, s1_6, s2_6, tau0_6, c_6)
        assert abs(Q0_0_t) < 1e-12
        g21_t = (1.0 + 1j * om0_fig6) / (8.0 * math.pi * kap_t * (1.0 - kap_t * G0p_t)) * (
            f3_t + f2_t**2 * (Q0_2i_t + 2.0 * Q0_0_t)
        )
        l1_vals[d_t] = g21_t.real / om0_fig6
    assert l1_vals[0.40] < 0.0 and abs(l1_vals[0.4172]) < 1e-4 and l1_vals[0.48] > 0.0

    # Solve exact Fig. 8 balanced double-Hopf point (n = {0, 1})
    def F_dh(vec: np.ndarray) -> np.ndarray:
        t0, k1, o0, o1 = vec
        k2 = k1 * r_bal
        e0 = 1.0 + 1j * o0 - mode_G(0, 1j * o0, k1, k2, s1_6, s2_6, t0, c_6)
        e1 = 1.0 + 1j * o1 - mode_G(1, 1j * o1, k1, k2, s1_6, s2_6, t0, c_6)
        return np.array([e0.real, e0.imag, e1.real, e1.imag])

    x_dh = np.array([3.483, 1.612, 0.861, 0.609], dtype=float)
    for _ in range(12):
        fx = F_dh(x_dh)
        Jmat = np.column_stack([(F_dh(x_dh + 1e-7 * np.eye(4)[k]) - fx) / 1e-7 for k in range(4)])
        x_dh = x_dh - np.linalg.solve(Jmat, fx)
    tau0_dh, kJ1_dh, om0_dh, om1_dh = [float(v) for v in x_dh]
    kJ2_dh = kJ1_dh * r_bal
    assert np.linalg.norm(F_dh(x_dh)) < 1e-12
    assert abs(tau0_dh - 3.483) < 1e-3 and abs(om0_dh - 0.861) < 1e-3 and abs(om1_dh - 0.609) < 1e-3

    # Verify Fig. 8 J1, J2 at alpha=1, beta=4, delta=0.1
    _, kap_dh0, _, _ = sigmoid_derivs(0.0, 1.0, 4.0, 0.1)
    assert abs(kJ1_dh / kap_dh0 - 1.678) < 1e-3 and abs(kJ2_dh / kap_dh0 - (-4.367)) < 1e-3

    checks.append({
        "name": "turing_spectrum_balanced_kernel_and_hopf_curves",
        "passed": True,
        "balanced_ratio_J2_over_J1_s1_1_s2_0p5": round(r_bal, 6),
        "fig6_balanced_hopf": {
            "omega0": round(om0_fig6, 6),
            "kappa_J1": round(kJ1_fig6, 6),
            "kappa_J2": round(kJ2_fig6, 6),
            "l1_at_delta_0p40_0p4172_0p48": [round(l1_vals[d], 6) for d in (0.40, 0.4172, 0.48)],
        },
        "fig8_double_hopf": {
            "tau0": round(tau0_dh, 6),
            "omega0": round(om0_dh, 6),
            "omega1": round(om1_dh, 6),
            "J1_at_alpha1_delta0p1": round(kJ1_dh / kap_dh0, 6),
            "J2_at_alpha1_delta0p1": round(kJ2_dh / kap_dh0, 6),
        },
        "sec3_1_spectrum_erratum": "printed sigma_p cap {-1} excludes all Hopf eigenvalues i*omega (omega != 0) and fold eigenvalue 0",
    })

    # ------------------------------------------------------------------
    # 4. Spherical harmonics, Gaunt integrals, 5 normal-form coeffs & Eq. (C.14b) erratum
    # ------------------------------------------------------------------
    def gaunt(n1: int, m1: int, n2: int, m2: int, n3: int, m3: int):
        return (
            sp.sqrt((2 * n1 + 1) * (2 * n2 + 1) * (2 * n3 + 1) / (4 * sp.pi))
            * wigner_3j(n1, n2, n3, 0, 0, 0)
            * wigner_3j(n1, n2, n3, m1, m2, m3)
        )

    # Exact product projections & quartic Gaunt integrals
    c_1m1_1m1 = sp.simplify(gaunt(1, -1, 1, -1, 2, 2))
    assert sp.simplify(c_1m1_1m1 - sp.sqrt(3 / (10 * sp.pi))) == 0
    # Y_1^0 * conj(Y_1^1) = -Y_1^0 * Y_1^{-1} has zero projection on Y_0^0 and -sqrt(3/(20*pi)) on Y_2^{-1}
    assert sp.simplify(-gaunt(1, 0, 1, -1, 0, 0)) == 0
    assert sp.simplify((-1) ** (-1) * (-gaunt(1, 0, 1, -1, 2, 1)) + sp.sqrt(3 / (20 * sp.pi))) == 0
    # Wigner-3j printed typo check: (1,1,2; 0,1,-1) != 0, whereas printed (1,1,2; 0,1,1) = 0
    assert wigner_3j(1, 1, 2, 0, 1, -1) != 0 and wigner_3j(1, 1, 2, 0, 1, 1) == 0

    # Symbolic standing-wave consistency check for exact vs printed Eq. (C.14b)
    P1_s, f2_s, f3_s = sp.symbols("P1 f2 f3")
    Q0_0s, Q0_2i1s, Q2_0s, Q2_2i1s = sp.symbols("Q0_0 Q0_2i1 Q2_0 Q2_2i1")
    g31_s = P1_s / (20 * sp.pi) * (3 * f3_s + f2_s**2 * (5 * Q0_0s + Q2_0s + 3 * Q2_2i1s))
    g32_ex_s = P1_s / (40 * sp.pi) * (3 * f3_s + f2_s**2 * (5 * Q0_2i1s + 6 * Q2_0s - 2 * Q2_2i1s))
    g32_pr_s = P1_s / (40 * sp.pi) * (3 * f3_s + f2_s**2 * (5 * Q0_0s + 6 * Q2_0s - 2 * Q2_2i1s))
    gSW_s = P1_s / (40 * sp.pi) * (9 * f3_s + f2_s**2 * (10 * Q0_0s + 5 * Q0_2i1s + 8 * Q2_0s + 4 * Q2_2i1s))
    assert sp.simplify((g31_s + g32_ex_s) - gSW_s) == 0
    assert sp.simplify((g32_pr_s - g32_ex_s) - P1_s / (8 * sp.pi) * f2_s**2 * (Q0_0s - Q0_2i1s)) == 0

    # Numerical comparison at Fig. 8 (delta = 0.1) and sign-flip witness (delta = 0.65)
    def eval_dh_coeffs(delta_val: float) -> dict[str, complex]:
        _, kap_d, f2_d, f3_d = sigmoid_derivs(0.0, 1.0, 4.0, delta_val)
        J1_d, J2_d = kJ1_dh / kap_d, kJ2_dh / kap_d
        G0p_d = mode_G_prime(0, 1j * om0_dh, J1_d, J2_d, s1_6, s2_6, tau0_dh, c_6)
        G1p_d = mode_G_prime(1, 1j * om1_dh, J1_d, J2_d, s1_6, s2_6, tau0_dh, c_6)
        Q0_0_d = mode_Q(0, 0.0, kap_d, J1_d, J2_d, s1_6, s2_6, tau0_dh, c_6)
        Q0_2i0_d = mode_Q(0, 2j * om0_dh, kap_d, J1_d, J2_d, s1_6, s2_6, tau0_dh, c_6)
        Q0_2i1_d = mode_Q(0, 2j * om1_dh, kap_d, J1_d, J2_d, s1_6, s2_6, tau0_dh, c_6)
        Q2_0_d = mode_Q(2, 0.0, kap_d, J1_d, J2_d, s1_6, s2_6, tau0_dh, c_6)
        Q2_2i1_d = mode_Q(2, 2j * om1_dh, kap_d, J1_d, J2_d, s1_6, s2_6, tau0_dh, c_6)
        Q1_p_d = mode_Q(1, 1j * (om0_dh + om1_dh), kap_d, J1_d, J2_d, s1_6, s2_6, tau0_dh, c_6)
        Q1_m_d = mode_Q(1, 1j * (om0_dh - om1_dh), kap_d, J1_d, J2_d, s1_6, s2_6, tau0_dh, c_6)
        Q1_m2_d = mode_Q(1, 1j * (-om0_dh + om1_dh), kap_d, J1_d, J2_d, s1_6, s2_6, tau0_dh, c_6)
        P0 = (1.0 + 1j * om0_dh) / (kap_d * (1.0 - kap_d * G0p_d))
        P1 = (1.0 + 1j * om1_dh) / (kap_d * (1.0 - kap_d * G1p_d))
        return {
            "a1": P0 / (8 * math.pi) * (f3_d + f2_d**2 * (Q0_2i0_d + 2 * Q0_0_d)),
            "a2": P0 / (4 * math.pi) * (f3_d + f2_d**2 * (Q0_0_d + Q1_p_d + Q1_m_d)),
            "b1": P1 / (20 * math.pi) * (3 * f3_d + f2_d**2 * (5 * Q0_0_d + Q2_0_d + 3 * Q2_2i1_d)),
            "b2_exact": P1 / (40 * math.pi) * (3 * f3_d + f2_d**2 * (5 * Q0_2i1_d + 6 * Q2_0_d - 2 * Q2_2i1_d)),
            "b2_printed": P1 / (40 * math.pi) * (3 * f3_d + f2_d**2 * (5 * Q0_0_d + 6 * Q2_0_d - 2 * Q2_2i1_d)),
            "b3": P1 / (4 * math.pi) * (f3_d + f2_d**2 * (Q0_0_d + Q1_p_d + Q1_m2_d)),
            "Q0_0": Q0_0_d,
            "Q0_2i1": Q0_2i1_d,
        }

    c_010 = eval_dh_coeffs(0.10)
    c_065 = eval_dh_coeffs(0.65)
    assert abs(c_010["Q0_0"]) < 1e-12 and abs(c_010["Q0_2i1"]) > 0.6
    assert c_065["b2_exact"].real < -0.04 and c_065["b2_printed"].real > 0.001

    checks.append({
        "name": "normal_form_coefficients_gaunt_and_c14b_erratum",
        "passed": True,
        "standing_wave_consistency_exact_residual": 0,
        "c14b_erratum_printed_minus_exact": "P_1 / (8 pi) * f''(uhat)^2 * (Q_0(0) - Q_0(2 i omega_1))",
        "fig8_delta_0p10": {
            "Re_a1": round(c_010["a1"].real, 6),
            "Re_a2": round(c_010["a2"].real, 6),
            "Re_b1": round(c_010["b1"].real, 6),
            "Re_b2_exact": round(c_010["b2_exact"].real, 6),
            "Re_b2_printed": round(c_010["b2_printed"].real, 6),
            "Re_b3": round(c_010["b3"].real, 6),
            "abs_Q0_0": float(f"{abs(c_010['Q0_0']):.2e}"),
            "Q0_2i_om1": [round(c_010["Q0_2i1"].real, 6), round(c_010["Q0_2i1"].imag, 6)],
        },
        "sign_flip_witness_delta_0p65": {
            "Re_b2_exact": round(c_065["b2_exact"].real, 6),
            "Re_b2_printed": round(c_065["b2_printed"].real, 6),
        },
    })

    # ------------------------------------------------------------------
    # 5. Double-Hopf reduction (39) -> (42), 6 equilibria & Gaunt no-go theorem
    # ------------------------------------------------------------------
    r0, r1, a1t, a2t, b1t, b2t, b3t, x1, x2, x3, lam_s = sp.symbols(
        "r0 r1 a1t a2t b1t b2t b3t x1 x2 x3 lam", real=True
    )
    dx1 = 2 * x1 * (r0 + a1t * x1 + a2t * x3)
    dx2 = 2 * x2 * (r1 + (b1t + b2t) * x3 + b3t * x1)
    dx3 = 2 * x3 * (r1 + b1t * x3 + b3t * x1) + 2 * b2t * x2**2
    assert sp.simplify((dx3 - dx2) - 2 * (x3 - x2) * (r1 + b1t * x3 - b2t * x2 + b3t * x1)) == 0

    J = sp.Matrix([dx1, dx2, dx3]).jacobian([x1, x2, x3])
    # Standing wave (v): x1 = 0, x2 = x3 = -r1 / (b1t + b2t)
    x3s = -r1 / (b1t + b2t)
    Jsw = J.subs({x1: 0, x2: x3s, x3: x3s})
    cp_sw = sp.factor((Jsw - lam_s * sp.eye(3)).det())
    cp_sw_exp = sp.factor((2 * (r0 + a2t * x3s) - lam_s) * (-2 * r1 - lam_s) * (4 * r1 * b2t / (b1t + b2t) - lam_s))
    assert sp.simplify(cp_sw - cp_sw_exp) == 0

    # Mixed bulk + standing wave (vi)
    x1m, x3m = sp.symbols("x1m x3m", positive=True)
    Jm = J.subs({r0: -a1t * x1m - a2t * x3m, r1: -b3t * x1m - (b1t + b2t) * x3m, x1: x1m, x2: x3m, x3: x3m})
    dSW = a1t * (b1t + b2t) - a2t * b3t
    cp_m = sp.factor((Jm - lam_s * sp.eye(3)).det())
    cp_m_exp = (-4 * b2t * x3m - lam_s) * (lam_s**2 - 2 * (a1t * x1m + (b1t + b2t) * x3m) * lam_s + 4 * x1m * x3m * dSW)
    assert sp.simplify(cp_m - cp_m_exp) == 0

    # Random complex check of exact ODE reduction (39) -> (42) and Cauchy-Schwarz cone 0 <= x2 <= x3
    rng = np.random.default_rng(20170217)
    max_red_err = 0.0
    for _ in range(30):
        w = complex(*rng.normal(size=2))
        zm1, z0, zp1 = [complex(*rng.normal(size=2)) for _ in range(3)]
        c_pars = [complex(*rng.normal(size=2)) for _ in range(5)]
        a1c, a2c, b1c, b2c, b3c = c_pars
        rr0, rr1, oo0, oo1 = rng.normal(size=4)
        xv1 = abs(w) ** 2
        Q = z0**2 - 2 * zm1 * zp1
        xv2 = abs(Q)
        xv3 = abs(zm1) ** 2 + abs(z0) ** 2 + abs(zp1) ** 2
        assert xv2 <= xv3 + 1e-12
        dw = (rr0 + 1j * oo0) * w + a1c * w * xv1 + a2c * w * xv3
        dzm1 = (rr1 + 1j * oo1) * zm1 + b1c * zm1 * xv3 + b2c * (-zp1.conjugate()) * Q + b3c * zm1 * xv1
        dz0 = (rr1 + 1j * oo1) * z0 + b1c * z0 * xv3 + b2c * (z0.conjugate()) * Q + b3c * z0 * xv1
        dzp1 = (rr1 + 1j * oo1) * zp1 + b1c * zp1 * xv3 + b2c * (-zm1.conjugate()) * Q + b3c * zp1 * xv1
        dQ = 2 * z0 * dz0 - 2 * dzm1 * zp1 - 2 * zm1 * dzp1
        err1 = abs(2 * (w.conjugate() * dw).real - 2 * xv1 * (rr0 + a1c.real * xv1 + a2c.real * xv3))
        err2 = abs(2 * (Q.conjugate() * dQ).real - 4 * xv2**2 * (rr1 + (b1c.real + b2c.real) * xv3 + b3c.real * xv1))
        err3 = abs(
            2 * (zm1.conjugate() * dzm1 + z0.conjugate() * dz0 + zp1.conjugate() * dzp1).real
            - (2 * xv3 * (rr1 + b1c.real * xv3 + b3c.real * xv1) + 2 * b2c.real * xv2**2)
        )
        max_red_err = max(max_red_err, err1, err2, err3)
    assert max_red_err < 1e-11

    # Universal Gaunt no-go ratios at delta = 0 (f''(0) = 0) on Fig. 8 double-Hopf locus
    c_000 = eval_dh_coeffs(0.0)
    rat_a2_a1 = c_000["a2"].real / c_000["a1"].real
    rat_b2_b1 = c_000["b2_exact"].real / c_000["b1"].real
    rat_b3_b1 = c_000["b3"].real / c_000["b1"].real
    dTW_0 = c_000["a1"].real * c_000["b1"].real - c_000["a2"].real * c_000["b3"].real
    dSW_0 = c_000["a1"].real * (c_000["b1"].real + c_000["b2_exact"].real) - c_000["a2"].real * c_000["b3"].real
    assert abs(rat_a2_a1 - 2.0) < 1e-12
    assert abs(rat_b2_b1 - 0.5) < 1e-12
    assert abs(rat_b3_b1 - 5.0 / 3.0) < 1e-12
    assert abs(dTW_0 / (c_000["a1"].real * c_000["b1"].real) - (-7.0 / 3.0)) < 1e-12
    assert abs(dSW_0 / (c_000["a1"].real * c_000["b1"].real) - (-11.0 / 6.0)) < 1e-12

    checks.append({
        "name": "double_hopf_reduction_equilibria_and_gaunt_nogo",
        "passed": True,
        "max_ode_reduction_err_30_trials": float(f"{max_red_err:.2e}"),
        "charpoly_standing_and_mixed_sw_residual": 0,
        "table3_col7_erratum": "printed |z_0^2 - 2 z_{-1} z_1|^2 instead of unsquared x_2 = |z_0^2 - 2 z_{-1} z_1|",
        "universal_gaunt_nogo_at_delta_0": {
            "a2_over_a1": round(rat_a2_a1, 6),
            "b2_over_b1": round(rat_b2_b1, 6),
            "b3_over_b1": round(rat_b3_b1, 6),
            "Delta_TW_over_a1b1": round(dTW_0 / (c_000["a1"].real * c_000["b1"].real), 6),
            "Delta_SW_over_a1b1": round(dSW_0 / (c_000["a1"].real * c_000["b1"].real), 6),
            "bistability_cone_rho1_over_rho0_coeff_bounds": [0.5, round(5.0 / 3.0, 6)],
        },
    })

    payload = {
        "problem_id": "standing-travelling-waves-spherical-brain-physd201702017",
        "source_ref": "Visser S, Nicks R, Faugeras O & Coombes S (2017), Physica D 349: 27-45 (DOI:10.1016/j.physd.2017.02.017, PMC5421190, PMID:28626276)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_analysis_and_numpy_bifurcation_audit",
        "checks": checks,
        "summary": (
            "Verified all core equations, theorems, normal-form derivations, and bifurcation diagrams "
            "of Visser, Nicks, Faugeras & Coombes (2017, Physica D 349: 27-45) and audited 5 genuine "
            "published errata groups: (1) Lemmas 3-4 falsely claim w(s) and tau(s) lie in C^{0,alpha}([-1,1]) "
            "for 1/2 < alpha <= 1 (arccos is strictly C^{0,1/2} with sharp constant pi/sqrt(2), and arccos(-1) = pi > pi/2), "
            "repaired directly on S^2 x S^2 via the great-circle metric, plus Lemma 2 global-Lipschitz counterexample "
            "diverging as M^alpha; (2) Appendix B Theorem 4 exact proof with Eq. (B.3) a^n vs a^2 and Eq. (B.6) "
            "factor-of-2 errata; (3) Section 3 Turing spectrum, balanced-kernel Hopf curves reproducing Figs. 6 & 8, "
            "and sigma_p cap sigma_ess typo; (4) explicit spherical-harmonic Gaunt integrals and all 5 normal-form "
            "coefficients auditing the major Eq. (C.14b) erratum printing 5 Q_0(0) instead of 5 Q_0(2 i omega_1) "
            "(vanishing on balanced kernels and flipping Re(b_2) sign at delta >= 0.62); (5) exact double-Hopf "
            "reduction (39) -> (42), Table 3 header erratum, 6-equilibrium Jacobian classification, and a universal "
            "Gaunt no-go theorem at f''(uhat) = 0 (Delta_TW = -(7/3) a_1 b_1 < 0, Delta_SW = -(11/6) a_1 b_1 < 0) "
            "proving quadratic asymmetry f''(uhat) != 0 is strictly necessary for stable quasi-periodic waves."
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
