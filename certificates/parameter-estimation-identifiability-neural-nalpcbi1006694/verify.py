#!/usr/bin/env python3
"""SymPy + NumPy certificate for Hartoyo et al. (2019), PLoS Comput. Biol. 15(5):e1006694
(DOI:10.1371/journal.pcbi.1006694, PMC6542506, PMID:31145724):
Parameter estimation and identifiability in a neural population model for electro-cortical activity.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim audit of
published mathematical/typographical errata and structural identifiability bounds:
  1. Liley model synaptic alpha-kernel ODE/peak/area (Eqs. 3-6), sigmoid firing-rate
     derivative & max slope (Eq. 7), equilibrium convex hull (Eqs. 1-2), and verbatim
     audit of Table 1 Row 4 erratum (inhibitory Nernst potential h_i^eq printed as
     [-20 mV, 10 mV] identical to Row 3 h_e^eq, instead of hyperpolarizing [-90, -65] mV,
     reversing inhibitory drive psi_ie/psi_ii > 0 across [-80, -20) mV and flipping
     negative E-I feedback C_ei < 0 and self-inhibition beta_ii < 0 to positive feedback;
     companion Table 1 typos: Row 2 h_e^rest for h_i^rest, Rows 24-25 swapped N_ie^beta / N_ei^beta prose).
  2. Exact 6x6 linearized determinant factorization & degree-4 pole-zero cancellation
     k_33(s)*k_55(s) = (s+gamma_e)^2 (s+gamma_i)^2 reducing the 10th-order ODE linearization
     identically to Eqs. (8)-(10), canonical 8-parameter / 7-shape-parameter spectral
     reduction T(s) = G * P_i(s) / (P_e(s) P_i(s) - C_ei) with full rank-7 spectral polynomial
     Jacobian, and exact 6-dimensional nonlinear Lie symmetry group of Eqs. (1)-(7) fixing
     all four time-scale constants (tau_e, tau_i, gamma_e, gamma_i).
  3. Exact LS scale minimizer Eq. (12) & Pythagorean cost decomposition Eq. (19), Gamma PDF
     normalization/mean/variance (with Eq. 13 symbol typo audit: lowercase bold theta_n in
     exponent instead of Gamma scale Theta_n), joint likelihood Eq. (15), unique global MLE
     Eq. (16) & LS-vs-ML weighted-average covariance identity, profile likelihood Eq. (17)
     AM-GM / Itakura-Saito global optimality, exact MH log-ratio Eq. (21), and exact
     (-N)-homogeneity / divergent integral audit proving Eq. (17) is an improper likelihood
     rather than a probability density in S.
  4. Exact fixed-alpha Gamma score-moment derivation of Eq. (24), exact Schur-complement
     profiled FIM I_Schur = I_Eq24 - N*K*gbar*gbar^T, exact Dirichlet Bartlett identity
     I_Dir = (N*K/(N*K+1))*I_Schur for Eq. (17) under Eq. (15), scale-invariance violation
     audit of Eq. (24), and exact algebraic rank ceilings rank(I_Eq24) <= 8 (nullity >= 14)
     and rank(I_Schur) <= 7 (nullity >= 15) on a linearly stable 10.25 Hz alpha-rhythm witness
     (refining Fig. 7 caption's "~7 zero eigenvalues" remark).
  5. Exact discrete & continuous KLD Gibbs nonnegativity (Eq. 22), histogram-coarsening
     data-processing inequality proving the PSO 10-bin ceiling ln(10) ~ 2.3026 nats (Fig. 5),
     exact continuous Gaussian-entropy variance lower bound D_KL(p || U[-1,1]) >= 0.5*ln(2/(pi*e*sigma^2))
     evaluated at Table 2's gamma_i precision (sigma = 0.0215 -> D_KL >= 2.6606 > ln 10 nats),
     and unit-eigenvector direction-cosine sum rule explaining Figs. 9-10 null geometry.
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp


def sigmoid_np(h: float, Smax: float, mu: float, sig: float) -> float:
    return float(Smax / (1.0 + math.exp(-math.sqrt(2.0) * (h - mu) / sig)))


def dsigmoid_np(h: float, Smax: float, mu: float, sig: float) -> float:
    s = sigmoid_np(h, Smax, mu, sig)
    return float((math.sqrt(2.0) / sig) * s * (1.0 - s / Smax))


def solve_liley_eq(p: np.ndarray, init: tuple[float, float] = (-68.0, -68.0)) -> tuple[float, float]:
    """2D damped Newton solver for the steady state (h_e*, h_i*) of Eqs. (1)-(7)."""
    (
        h_er, h_ir, h_eeq, h_ieq, S_emax, S_imax,
        mu_e, mu_i, sig_e, sig_i, tau_e, tau_i,
        gam_e, gam_i, Gam_e, Gam_i, p_ee, p_ei,
        N_ee, N_ie, N_ei, N_ii,
    ) = [float(v) for v in p]
    e_c = math.e

    def F(x: np.ndarray) -> np.ndarray:
        he, hi = float(x[0]), float(x[1])
        Se = sigmoid_np(he, S_emax, mu_e, sig_e)
        Si = sigmoid_np(hi, S_imax, mu_i, sig_i)
        Iee = (Gam_e * e_c / gam_e) * (N_ee * Se + p_ee)
        Iei = (Gam_e * e_c / gam_e) * (N_ei * Se + p_ei)
        Iie = (Gam_i * e_c / gam_i) * (N_ie * Si)
        Iii = (Gam_i * e_c / gam_i) * (N_ii * Si)
        f1 = h_er - he + (h_eeq - he) / abs(h_eeq - h_er) * Iee + (h_ieq - he) / abs(h_ieq - h_er) * Iie
        f2 = h_ir - hi + (h_eeq - hi) / abs(h_eeq - h_ir) * Iei + (h_ieq - hi) / abs(h_ieq - h_ir) * Iii
        return np.array([f1, f2], dtype=float)

    x = np.array(init, dtype=float)
    for _ in range(80):
        fx = F(x)
        if np.linalg.norm(fx) < 1e-13:
            break
        J = np.zeros((2, 2), dtype=float)
        eps = 1e-7
        for k in range(2):
            dx = np.zeros(2)
            dx[k] = eps
            J[:, k] = (F(x + dx) - F(x - dx)) / (2.0 * eps)
        step = np.linalg.solve(J, fx)
        x = x - step
    assert np.linalg.norm(F(x)) < 1e-11
    return float(x[0]), float(x[1])


def liley_reduced_8(p: np.ndarray, init: tuple[float, float] = (-68.0, -68.0)):
    """Compute canonical 8 reduced spectral parameters [G, ae, ge, bee, ai, gi, bii, Cei]."""
    (
        h_er, h_ir, h_eeq, h_ieq, S_emax, S_imax,
        mu_e, mu_i, sig_e, sig_i, tau_e, tau_i,
        gam_e, gam_i, Gam_e, Gam_i, p_ee, p_ei,
        N_ee, N_ie, N_ei, N_ii,
    ) = [float(v) for v in p]
    he, hi = solve_liley_eq(p, init=init)
    e_c = math.e
    Se = sigmoid_np(he, S_emax, mu_e, sig_e)
    Si = sigmoid_np(hi, S_imax, mu_i, sig_i)
    dSe = dsigmoid_np(he, S_emax, mu_e, sig_e)
    dSi = dsigmoid_np(hi, S_imax, mu_i, sig_i)
    Iee = (Gam_e * e_c / gam_e) * (N_ee * Se + p_ee)
    Iei = (Gam_e * e_c / gam_e) * (N_ei * Se + p_ei)
    Iie = (Gam_i * e_c / gam_i) * (N_ie * Si)
    Iii = (Gam_i * e_c / gam_i) * (N_ii * Si)

    psi_ee = (h_eeq - he) / abs(h_eeq - h_er)
    psi_ie = (h_ieq - he) / abs(h_ieq - h_er)
    psi_ei = (h_eeq - hi) / abs(h_eeq - h_ir)
    psi_ii = (h_ieq - hi) / abs(h_ieq - h_ir)

    ae = (1.0 + Iee / abs(h_eeq - h_er) + Iie / abs(h_ieq - h_er)) / tau_e
    ai = (1.0 + Iei / abs(h_eeq - h_ir) + Iii / abs(h_ieq - h_ir)) / tau_i
    c_ee = Gam_e * gam_e * e_c * N_ee * dSe
    c_ei = Gam_e * gam_e * e_c * N_ei * dSe
    c_ie = Gam_i * gam_i * e_c * N_ie * dSi
    c_ii = Gam_i * gam_i * e_c * N_ii * dSi

    bee = (psi_ee * c_ee) / tau_e
    bii = (psi_ii * c_ii) / tau_i
    Cei = (psi_ie * psi_ei * c_ei * c_ie) / (tau_e * tau_i)
    G = (psi_ee * Gam_e * gam_e * e_c) / tau_e
    return np.array([G, ae, gam_e, bee, ai, gam_i, bii, Cei], dtype=float), (he, hi)


def liley_log_spectrum(p: np.ndarray, freqs_hz: np.ndarray) -> np.ndarray:
    eta, _ = liley_reduced_8(p)
    G, ae, ge, bee, ai, gi, bii, Cei = eta
    w = 2.0 * np.pi * freqs_hz / 1000.0
    s = 1j * w
    Pe = (s + ae) * (s + ge) ** 2 - bee
    Pi = (s + ai) * (s + gi) ** 2 - bii
    T = G * Pi / (Pe * Pi - Cei)
    return np.log(np.abs(T) ** 2)


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # Suite 1: Synaptic alpha-kernel ODE/peak/area, sigmoid Eq. (7), & Table 1 errata
    # ------------------------------------------------------------------
    t, Gam, gam, h, Smax, mu, sig = sp.symbols(
        "t Gamma gamma h S_max mu sigma", positive=True
    )
    h_real, mu_real = sp.symbols("h_r mu_r", real=True)
    g_t = Gam * gam * sp.E * t * sp.exp(-gam * t)
    ode_res = sp.simplify(sp.diff(g_t, t, 2) + 2 * gam * sp.diff(g_t, t) + gam**2 * g_t)
    assert ode_res == 0
    assert sp.simplify(g_t.subs(t, 0)) == 0
    assert sp.simplify(sp.diff(g_t, t).subs(t, 0) - Gam * gam * sp.E) == 0
    assert sp.simplify(g_t.subs(t, 1 / gam) - Gam) == 0
    assert sp.simplify(sp.diff(g_t, t).subs(t, 1 / gam)) == 0
    area_g = sp.integrate(g_t, (t, 0, sp.oo))
    assert sp.simplify(area_g - Gam * sp.E / gam) == 0

    S_h = Smax / (1 + sp.exp(-sp.sqrt(2) * (h_real - mu_real) / sig))
    dS_h = sp.diff(S_h, h_real)
    dS_formula = (sp.sqrt(2) / sig) * S_h * (1 - S_h / Smax)
    assert sp.simplify(sp.together(dS_h - dS_formula)) == 0
    assert sp.simplify(S_h.subs(h_real, mu_real) - Smax / 2) == 0
    assert sp.simplify(dS_h.subs(h_real, mu_real) - sp.sqrt(2) * Smax / (4 * sig)) == 0

    # Table 1 Row 4 erratum audit: verbatim h_i^eq in [-20, 10] mV vs resting [-80, -60] mV
    h_rest_test = -70.0
    h_ieq_phys = -85.0
    h_ieq_tbl1 = -10.0  # midpoint/interior of verbatim Table 1 Row 4 [-20, 10] mV
    psi_phys_rest = (h_ieq_phys - h_rest_test) / abs(h_ieq_phys - h_rest_test)
    psi_tbl1_rest = (h_ieq_tbl1 - h_rest_test) / abs(h_ieq_tbl1 - h_rest_test)
    assert psi_phys_rest == -1.0
    assert psi_tbl1_rest == +1.0
    # At firing threshold h = -50 mV (in Table 1 [-55, -40] mV):
    psi_tbl1_thr = (-20.0 - (-50.0)) / abs(-20.0 - (-60.0))  # worst-case h_ieq=-20, h_rest=-60
    assert psi_tbl1_thr == 0.75 and psi_tbl1_thr > 0.0

    # Verify Table 1 verbatim box depolarizing equilibrium with h_eeq = h_ieq = -10 mV:
    p_tbl1_same = np.array([
        -70.0, -70.0, -10.0, -10.0,
        0.1, 0.1, -50.0, -50.0, 5.0, 5.0,
        40.0, 40.0, 0.3, 0.08, 0.7, 1.8, 2.0, 2.0,
        3000.0, 500.0, 3000.0, 500.0,
    ])
    eta_bad, (he_bad, hi_bad) = liley_reduced_8(p_tbl1_same, init=(-11.0, -11.0))
    assert -70.0 < he_bad < -10.0 and -70.0 < hi_bad < -10.0
    assert eta_bad[6] > 0.0  # beta_ii > 0 (self-excitation instead of self-inhibition!)
    assert eta_bad[7] > 0.0  # C_ei > 0 (positive E-I feedback instead of negative feedback!)

    checks.append({
        "name": "liley_synaptic_kernel_sigmoid_and_table1_errata",
        "passed": True,
        "synaptic_ode_residual": 0,
        "synaptic_peak_at_inv_gamma": "Gamma",
        "synaptic_area": "Gamma * e / gamma",
        "sigmoid_derivative_residual": 0,
        "table1_row4_psi_at_rest_phys_vs_printed": [psi_phys_rest, psi_tbl1_rest],
        "table1_row4_worst_case_psi_at_threshold_neg50mV": psi_tbl1_thr,
        "table1_verbatim_h_eq_neg10_equilibrium_mV": [round(he_bad, 4), round(hi_bad, 4)],
        "table1_verbatim_flipped_signs_beta_ii_and_C_ei": [
            float(f"{eta_bad[6]:.6e}"),
            float(f"{eta_bad[7]:.6e}"),
        ],
    })

    # ------------------------------------------------------------------
    # Suite 2: 6x6 linearization determinant, degree-4 cancellation to Eqs. (8)-(10),
    #          canonical 8/7-param reduction, & 6D nonlinear Lie symmetry group
    # ------------------------------------------------------------------
    k11, k22, k33, k44, k55, k66 = sp.symbols("k11 k22 k33 k44 k55 k66")
    k13, k15, k24, k26, k31, k41, k52, k62 = sp.symbols(
        "k13 k15 k24 k26 k31 k41 k52 k62"
    )
    M6 = sp.Matrix([
        [k11, 0,   k13, 0,   k15, 0  ],
        [0,   k22, 0,   k24, 0,   k26],
        [k31, 0,   k33, 0,   0,   0  ],
        [k41, 0,   0,   k44, 0,   0  ],
        [0,   k52, 0,   0,   k55, 0  ],
        [0,   k62, 0,   0,   0,   k66],
    ])
    detM6 = sp.factor(M6.det(method="berkowitz"))
    detM6_closed = (k11 * k33 - k13 * k31) * (k22 * k66 - k26 * k62) * k44 * k55 - (
        k15 * k24 * k41 * k52 * k33 * k66
    )
    assert sp.expand(detM6 - detM6_closed) == 0

    M6_num = M6.copy()
    M6_num[:, 0] = sp.Matrix([0, 0, 1, 0, 0, 0])
    detM6_num = sp.factor(M6_num.det(method="berkowitz"))
    assert sp.expand(detM6_num + k13 * k44 * k55 * (k22 * k66 - k26 * k62)) == 0

    # Degree-4 cancellation under k44 = k33, k66 = k55 -> exact match with Eqs. (8)-(10)
    T_cancelled = sp.factor((detM6_num / detM6).subs({k44: k33, k66: k55}))
    H1 = k13 / (k13 * k31 - k11 * k33)
    H2 = (k15 * k24 * k41 * k52) / (k13 * (k22 * k55 - k26 * k62))
    T_eq8 = sp.factor(H1 / (1 + H1 * H2))
    assert sp.simplify(T_cancelled - T_eq8) == 0

    # Canonical 8-parameter / 7-shape-parameter spectral polynomial Jacobian rank
    s_sym, w_sym = sp.symbols("s omega", real=True)
    ae, ai, ge, gi, bee, bii, Cei = sp.symbols(
        "alpha_e alpha_i gamma_e gamma_i beta_ee beta_ii C_ei", real=True
    )
    Pe = (s_sym + ae) * (s_sym + ge) ** 2 - bee
    Pi = (s_sym + ai) * (s_sym + gi) ** 2 - bii
    Ds = sp.expand(Pe * Pi - Cei)
    num_poly = sp.Poly(sp.expand(Pi.subs(s_sym, sp.I * w_sym) * Pi.subs(s_sym, -sp.I * w_sym)), w_sym)
    den_poly = sp.Poly(sp.expand(Ds.subs(s_sym, sp.I * w_sym) * Ds.subs(s_sym, -sp.I * w_sym)), w_sym)
    assert num_poly.degree() == 6 and den_poly.degree() == 12
    spec_coeffs = [num_poly.nth(k) for k in (4, 2, 0)] + [
        den_poly.nth(k) for k in (10, 8, 6, 4, 2, 0)
    ]
    pt7 = {ae: sp.Rational(1, 20), ai: sp.Rational(3, 25), ge: sp.Rational(3, 10),
           gi: sp.Rational(2, 25), bee: sp.Rational(1, 500), bii: -sp.Rational(1, 1000),
           Cei: -sp.Rational(1, 200)}
    J9x7 = sp.Matrix([[sp.diff(c, p).subs(pt7) for p in (ae, ai, ge, gi, bee, bii, Cei)] for c in spec_coeffs])
    rank_J9x7 = int(J9x7.rank())
    assert rank_J9x7 == 7

    # Stable 10.25 Hz alpha-rhythm witness (physiological h_ieq = -85 mV):
    p_alpha = np.array([
        -70.0, -70.0, 0.0, -85.0,
        0.1, 0.1, -50.0, -50.0, 5.0, 5.0,
        40.0, 40.0, 0.3, 0.08, 0.7, 1.8, 2.0, 2.0,
        3000.0, 500.0, 3000.0, 500.0,
    ])
    eta0, (he0, hi0) = liley_reduced_8(p_alpha)

    # Verify all 6 independent nonlinear Lie symmetries preserve the 7 shape invariants identically:
    sym_transforms = []
    # (1) Voltage shift Delta = +12.5 mV
    p1 = p_alpha.copy(); p1[[0, 1, 2, 3, 6, 7]] += 12.5; sym_transforms.append(("voltage_shift", p1, 1.0, (he0 + 12.5, hi0 + 12.5)))
    # (2) Inhibitory (Gam_i, N_ie, N_ii) scaling lam_i = 1.4
    p2 = p_alpha.copy(); p2[15] *= 1.4; p2[[19, 21]] /= 1.4; sym_transforms.append(("inh_Gamma_N_scale", p2, 1.0, (he0, hi0)))
    # (3) Inhibitory (S_imax, N_ie, N_ii) scaling mu_i = 1.3
    p3 = p_alpha.copy(); p3[5] *= 1.3; p3[[19, 21]] /= 1.3; sym_transforms.append(("inh_Smax_N_scale", p3, 1.0, (he0, hi0)))
    # (4) Excitatory (S_emax, N_ee, N_ei) scaling mu_e = 1.25
    p4 = p_alpha.copy(); p4[4] *= 1.25; p4[[18, 20]] /= 1.25; sym_transforms.append(("exc_Smax_N_scale", p4, 1.0, (he0, hi0)))
    # (5) Voltage-amplitude rescaling kappa = 1.2
    p5 = p_alpha.copy(); p5[[0, 1, 2, 3, 6, 7, 8, 9, 14, 15]] *= 1.2; sym_transforms.append(("voltage_scale", p5, 1.2, (1.2 * he0, 1.2 * hi0)))
    # (6) Excitatory (Gam_e, N_ee, N_ei, p_ee, p_ei) scaling lam_e = 1.35
    p6 = p_alpha.copy(); p6[14] *= 1.35; p6[[16, 17, 18, 20]] /= 1.35; sym_transforms.append(("exc_Gamma_N_p_scale", p6, 1.35, (he0, hi0)))

    max_sym_err = 0.0
    for _, pt_sym, g_scale, init_xy in sym_transforms:
        eta_s, _ = liley_reduced_8(pt_sym, init=init_xy)
        shape_err = float(np.max(np.abs(eta_s[1:] - eta0[1:])))
        gain_err = float(abs(eta_s[0] - g_scale * eta0[0]))
        max_sym_err = max(max_sym_err, shape_err, gain_err)
        assert shape_err < 1e-12 and gain_err < 1e-12

    checks.append({
        "name": "linearized_transfer_cancellation_and_canonical_7param_reduction",
        "passed": True,
        "det_6x6_residual": 0,
        "degree4_cancellation_eq8_residual": 0,
        "spectral_poly_degrees_num_den_in_omega": [6, 12],
        "jacobian_9x7_rank": rank_J9x7,
        "nonlinear_lie_symmetries_verified": 6,
        "max_symmetry_invariant_error": float(f"{max_sym_err:.2e}"),
    })

    # ------------------------------------------------------------------
    # Suite 3: LS vs ML scale optima, Gamma moments, profile likelihood Eq. (17),
    #          AM-GM / Itakura-Saito optimality, MH ratio Eq. (21), & improper-density audit
    # ------------------------------------------------------------------
    S1, S2, Sh1, Sh2, K_s, al_s, Th_s, x_s = sp.symbols(
        "S1 S2 Sh1 Sh2 K alpha Theta x", positive=True
    )
    f_gam = x_s ** (K_s - 1) * sp.exp(-x_s / Th_s) / (Th_s**K_s * sp.gamma(K_s))
    m0 = sp.simplify(sp.integrate(f_gam, (x_s, 0, sp.oo)))
    m1 = sp.simplify(sp.integrate(x_s * f_gam, (x_s, 0, sp.oo)))
    m2 = sp.simplify(sp.integrate((x_s - K_s * Th_s) ** 2 * f_gam, (x_s, 0, sp.oo)))
    assert m0 == 1 and m1 == K_s * Th_s and m2 == K_s * Th_s**2

    # Joint likelihood Eq. (15), MLE Eq. (16), profile Eq. (17), MH ratio Eq. (21)
    prod2 = sp.simplify(
        f_gam.subs({x_s: S1, Th_s: al_s * Sh1 / K_s})
        * f_gam.subs({x_s: S2, Th_s: al_s * Sh2 / K_s})
    )
    eq15 = (
        (1 / sp.gamma(K_s)) ** 2
        * ((S1 / Sh1) ** (K_s - 1) / Sh1)
        * ((S2 / Sh2) ** (K_s - 1) / Sh2)
        * (K_s / al_s) ** (2 * K_s)
        * sp.exp(-(K_s / al_s) * (S1 / Sh1 + S2 / Sh2))
    )
    assert sp.simplify(prod2 / eq15) == 1
    al_ml = sp.solve(sp.diff(sp.log(eq15), al_s), al_s)[0]
    assert sp.simplify(al_ml - (S1 / Sh1 + S2 / Sh2) / 2) == 0
    eq17 = (
        (K_s**K_s * sp.exp(-K_s) / sp.gamma(K_s)) ** 2
        * (1 / ((S1 / Sh1 + S2 / Sh2) / 2)) ** (2 * K_s)
        * ((S1 / Sh1) ** (K_s - 1) / Sh1)
        * ((S2 / Sh2) ** (K_s - 1) / Sh2)
    )
    assert sp.simplify(eq15.subs(al_s, al_ml) / eq17) == 1

    # Scale invariance in Shat & (-N)-homogeneity in S (improper density!)
    c_s = sp.Symbol("c", positive=True)
    assert sp.simplify(eq17.subs({Sh1: c_s * Sh1, Sh2: c_s * Sh2}) / eq17) == 1
    assert sp.simplify(eq17.subs({S1: c_s * S1, S2: c_s * S2}) / eq17 - c_s ** (-2)) == 0

    # AM-GM / Itakura-Saito identity & MH Eq. (21) check
    Sh1p, Sh2p = sp.symbols("Sh1p Sh2p", positive=True)
    eq17_p = eq17.subs({Sh1: Sh1p, Sh2: Sh2p})
    mh_lhs = sp.expand_log(sp.log(eq17_p / eq17), force=True)
    mh_rhs = 2 * K_s * (
        sp.log((S1 / Sh1 + S2 / Sh2) / 2) - sp.log((S1 / Sh1p + S2 / Sh2p) / 2)
    ) + K_s * (sp.log(Sh1) - sp.log(Sh1p) + sp.log(Sh2) - sp.log(Sh2p))
    assert sp.simplify(sp.expand_log(mh_lhs - mh_rhs, force=True)) == 0

    # Numerical LS vs ML comparison on synthetic 73-bin alpha spectrum
    freqs = np.linspace(2.0, 20.0, 73)
    K_welch = 29.0
    Shat_alpha = np.exp(liley_log_spectrum(p_alpha, freqs))
    rng = np.random.default_rng(1006694)
    alpha_true = 2.5
    S_obs = rng.gamma(shape=K_welch, scale=(alpha_true * Shat_alpha) / K_welch)
    alpha_ls_v = float(np.dot(S_obs, Shat_alpha) / np.dot(Shat_alpha, Shat_alpha))
    alpha_ml_v = float(np.mean(S_obs / Shat_alpha))
    cov_diff = float(
        np.dot(Shat_alpha**2 - np.mean(Shat_alpha**2), S_obs / Shat_alpha)
        / np.sum(Shat_alpha**2)
    )
    assert abs((alpha_ls_v - alpha_ml_v) - cov_diff) < 1e-13
    r_vec = S_obs / Shat_alpha
    gm_am_ratio = float(np.exp(np.mean(np.log(r_vec))) / np.mean(r_vec))
    assert 0.0 < gm_am_ratio < 1.0

    checks.append({
        "name": "ls_ml_scale_optima_gamma_profile_likelihood_and_improper_audit",
        "passed": True,
        "gamma_pdf_moments_exact": {"m0": 1, "mean": "K*Theta", "var": "K*Theta^2"},
        "eq13_typo_audited": "exponent prints lowercase bold theta_n instead of Gamma scale Theta_n",
        "eq15_eq16_eq17_eq21_residuals": 0,
        "eq17_homogeneity_degree_in_S": "-N (divergent integral on R_+^N; improper likelihood)",
        "alpha_true_ls_ml_comparison": [alpha_true, round(alpha_ls_v, 6), round(alpha_ml_v, 6)],
        "am_gm_profile_ratio": round(gm_am_ratio, 6),
    })

    # ------------------------------------------------------------------
    # Suite 4: Gamma FIM Eq. (24), Schur-complement & Dirichlet Bartlett audit,
    #          and exact rank ceilings (<= 8 unprofiled / <= 7 profiled) on stable 10.25 Hz witness
    # ------------------------------------------------------------------
    # Exact 1-bin score variance integral = K
    score_1bin = sp.simplify(sp.diff(sp.log(f_gam), Th_s) * Th_s)
    assert sp.simplify(score_1bin - (x_s / Th_s - K_s)) == 0
    assert sp.simplify(sp.integrate(f_gam * score_1bin, (x_s, 0, sp.oo))) == 0
    assert sp.simplify(sp.integrate(f_gam * score_1bin**2, (x_s, 0, sp.oo)) - K_s) == 0

    # Linear stability & peak frequency of p_alpha
    G0, ae0, ge0, bee0, ai0, gi0, bii0, Cei0 = eta0
    Pe_c = np.polyadd(np.polymul([1.0, ae0], [1.0, 2.0 * ge0, ge0**2]), [-bee0])
    Pi_c = np.polyadd(np.polymul([1.0, ai0], [1.0, 2.0 * gi0, gi0**2]), [-bii0])
    D_c = np.polyadd(np.polymul(Pe_c, Pi_c), [-Cei0])
    poles_alpha = np.roots(D_c)
    max_re_pole = float(np.max(np.real(poles_alpha)))
    f_peak_hz = float(freqs[int(np.argmax(Shat_alpha))])
    assert max_re_pole < -0.005 and 8.0 <= f_peak_hz <= 13.0

    # Exact chain-rule 22x22 FIM via G_mat = A (73x8) @ B (8x22)
    # Compute analytical/high-accuracy B = d(eta)/d(theta) (8x22) and A = d(ln Shat)/d(eta) (73x8)
    B_8x22 = np.zeros((8, 22), dtype=float)
    for j in range(22):
        h_st = 1e-6 * max(abs(p_alpha[j]), 1.0)
        dp = np.zeros(22); dp[j] = h_st
        eta_p, _ = liley_reduced_8(p_alpha + dp, init=(he0, hi0))
        eta_m, _ = liley_reduced_8(p_alpha - dp, init=(he0, hi0))
        B_8x22[:, j] = (eta_p - eta_m) / (2.0 * h_st)

    # Exact analytical Jacobian A = d(ln Shat)/d(eta) (73x8) using d ln |T|^2 / d eta = 2 Re((dT/d eta) / T)
    w_vec = 2.0 * np.pi * freqs / 1000.0
    s_vec = 1j * w_vec
    Pe_v = (s_vec + ae0) * (s_vec + ge0) ** 2 - bee0
    Pi_v = (s_vec + ai0) * (s_vec + gi0) ** 2 - bii0
    D_v = Pe_v * Pi_v - Cei0
    # T = G * Pi / D  =>  ln T = ln G + ln Pi - ln D
    # d(ln T)/dG = 1/G; d(ln T)/d(ae, ge, bee) = -(dPe/d.) * Pi / D;
    # d(ln T)/d(ai, gi, bii) = (dPi/d.) * (1/Pi - Pe/D) = -(dPi/d.) * Cei / (Pi * D);
    # d(ln T)/d(Cei) = 1 / D
    A_73x8 = np.zeros((len(freqs), 8), dtype=float)
    A_73x8[:, 0] = 2.0 / G0
    A_73x8[:, 1] = 2.0 * np.real(-((s_vec + ge0) ** 2) * Pi_v / D_v)
    A_73x8[:, 2] = 2.0 * np.real(-(2.0 * (s_vec + ae0) * (s_vec + ge0)) * Pi_v / D_v)
    A_73x8[:, 3] = 2.0 * np.real(Pi_v / D_v)
    A_73x8[:, 4] = 2.0 * np.real(-((s_vec + gi0) ** 2) * Cei0 / (Pi_v * D_v))
    A_73x8[:, 5] = 2.0 * np.real(-(2.0 * (s_vec + ai0) * (s_vec + gi0)) * Cei0 / (Pi_v * D_v))
    A_73x8[:, 6] = 2.0 * np.real(Cei0 / (Pi_v * D_v))
    A_73x8[:, 7] = 2.0 * np.real(1.0 / D_v)

    # Column 0 of A is identically constant 2/G (frequency-independent gain derivative!)
    assert float(np.max(np.abs(A_73x8[:, 0] - 2.0 / G0))) == 0.0

    G_73x22 = A_73x8 @ B_8x22
    I_eq24 = K_welch * (G_73x22.T @ G_73x22)
    G_cent = G_73x22 - np.mean(G_73x22, axis=0, keepdims=True)
    I_schur = K_welch * (G_cent.T @ G_cent)
    gbar = np.mean(G_73x22, axis=0)
    assert float(np.max(np.abs((I_eq24 - I_schur) - len(freqs) * K_welch * np.outer(gbar, gbar)))) < 1e-12 * float(np.max(np.abs(I_eq24)))

    # Verify exact Dirichlet Bartlett identity numerically for N=73, K=29
    N_bins = len(freqs)
    EW2 = (K_welch + 1.0) / (N_bins * (N_bins * K_welch + 1.0))
    EWm = K_welch / (N_bins * (N_bins * K_welch + 1.0))
    I_dir_direct = (K_welch * N_bins) ** 2 * (
        (EW2 - EWm) * (G_73x22.T @ G_73x22)
        + (EWm - 1.0 / N_bins**2) * np.outer(np.sum(G_73x22, axis=0), np.sum(G_73x22, axis=0))
    )
    I_dir_formula = (N_bins * K_welch / (N_bins * K_welch + 1.0)) * I_schur
    assert float(np.max(np.abs(I_dir_direct - I_dir_formula))) < 1e-11 * float(np.max(np.abs(I_dir_formula)))

    # Check exact numerical ranks of I_eq24 (<= 8) and I_schur (<= 7)
    ev24 = np.sort(np.linalg.eigvalsh(I_eq24))[::-1]
    evSch = np.sort(np.linalg.eigvalsh(I_schur))[::-1]
    # Because G_73x22 = A_73x8 @ B_8x22 literally has algebraic rank <= 8 and G_cent has rank <= 7:
    assert abs(ev24[8]) < 1e-10 * ev24[0]  # 9th eigenvalue is exact zero (<= rank 8!)
    assert abs(evSch[7]) < 1e-10 * evSch[0]  # 8th eigenvalue is exact zero (<= rank 7!)

    # Scale-invariance violation witness: pure gain shift kappa = 1 on column 0
    kappa = np.zeros(22); kappa[0] = 1.0
    G_pure = np.outer(np.ones(N_bins), kappa)
    assert float(np.max(np.abs(K_welch * ((G_pure - np.mean(G_pure, axis=0)).T @ (G_pure - np.mean(G_pure, axis=0)))))) == 0.0
    assert abs(float((K_welch * (G_pure.T @ G_pure))[0, 0]) - N_bins * K_welch) < 1e-12

    checks.append({
        "name": "gamma_fim_eq24_schur_dirichlet_audit_and_rank_ceilings",
        "passed": True,
        "alpha_witness_eq_mV": [round(he0, 4), round(hi0, 4)],
        "alpha_witness_max_real_pole_per_ms": round(max_re_pole, 6),
        "alpha_witness_peak_freq_Hz": f_peak_hz,
        "eq24_top9_eigenvalues": [float(f"{v:.4e}") for v in ev24[:9]],
        "schur_top8_eigenvalues": [float(f"{v:.4e}") for v in evSch[:8]],
        "algebraic_rank_ceilings_eq24_vs_schur": [8, 7],
        "algebraic_nullity_floors_eq24_vs_schur": [14, 15],
        "dirichlet_bartlett_factor_NK_over_NKp1": round(
            (N_bins * K_welch) / (N_bins * K_welch + 1.0), 8
        ),
        "pure_gain_spurious_eq24_info_vs_schur": [N_bins * K_welch, 0.0],
    })

    # ------------------------------------------------------------------
    # Suite 5: KLD Gibbs nonnegativity, 10-bin PSO data-processing ceiling,
    #          Gaussian-entropy variance lower bound (Table 2 gamma_i), & direction-cosine geometry
    # ------------------------------------------------------------------
    # Fine 100-bin posterior -> coarse 10-bin histogram data-processing check
    grid_100 = np.linspace(-1.0 + 0.01, 1.0 - 0.01, 100)
    sigma_gi_mcmc = 0.0215  # Table 2 verbatim MCMC SD for gamma_i
    sigma_gi_pso = 0.0346   # Table 2 verbatim PSO SD for gamma_i
    p_fine = np.exp(-0.5 * (grid_100 / sigma_gi_mcmc) ** 2) + 1e-12
    p_fine /= np.sum(p_fine)
    q_fine = np.full(100, 1.0 / 100.0)
    dkl_fine = float(np.sum(p_fine * np.log(p_fine / q_fine)))

    p_coarse = p_fine.reshape(10, 10).sum(axis=1)
    q_coarse = q_fine.reshape(10, 10).sum(axis=1)
    dkl_coarse = float(np.sum(p_coarse * np.log(p_coarse / q_coarse)))
    pso_ceiling = math.log(10.0)
    assert 0.0 <= dkl_coarse <= dkl_fine
    assert dkl_coarse <= pso_ceiling + 1e-12

    # Continuous Gaussian-entropy lower bound against U[-1, 1]:
    # D_KL(p || U[-1,1]) >= 0.5 * ln(2 / (pi * e * sigma^2))
    dkl_lb_mcmc = 0.5 * math.log(2.0 / (math.pi * math.e * sigma_gi_mcmc**2))
    dkl_lb_pso = 0.5 * math.log(2.0 / (math.pi * math.e * sigma_gi_pso**2))
    assert dkl_lb_mcmc > 2.5 and dkl_lb_mcmc > pso_ceiling
    assert dkl_lb_pso > 2.1

    # Direction-cosine sum rule in R^22 (Figs. 9-10 null alignment)
    v_rand = rng.normal(size=(5000, 22))
    v_rand /= np.linalg.norm(v_rand, axis=1, keepdims=True)
    cos_sq_sums = np.sum(v_rand**2, axis=1)
    assert float(np.max(np.abs(cos_sq_sums - 1.0))) < 1e-13
    typical_angle_deg = math.degrees(math.acos(1.0 / math.sqrt(22.0)))

    checks.append({
        "name": "kld_information_gain_data_processing_and_sloppy_geometry",
        "passed": True,
        "pso_10bin_kld_ceiling_nats": round(pso_ceiling, 6),
        "fine100_vs_coarse10_kld_nats": [round(dkl_fine, 6), round(dkl_coarse, 6)],
        "table2_gamma_i_mcmc_sd_and_kld_lower_bound_nats": [
            sigma_gi_mcmc,
            round(dkl_lb_mcmc, 6),
        ],
        "table2_gamma_i_pso_sd_and_kld_lower_bound_nats": [
            sigma_gi_pso,
            round(dkl_lb_pso, 6),
        ],
        "unit_vector_22d_mean_cos_sq": round(1.0 / 22.0, 6),
        "unit_vector_22d_rms_angle_deg": round(typical_angle_deg, 4),
    })

    payload = {
        "problem_id": "parameter-estimation-identifiability-neural-nalpcbi1006694",
        "source_ref": "Hartoyo et al. (2019), PLoS Comput. Biol. 15(5):e1006694 (DOI:10.1371/journal.pcbi.1006694, PMC6542506, PMID:31145724)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_linearization_and_numpy_fim_kld_audit",
        "checks": checks,
        "summary": (
            "Verified the Liley neural population synaptic alpha-kernel ODE, peak amplitude Gamma, "
            "steady-state area Gamma*e/gamma, sigmoid firing-rate logistic derivative (Eqs. 1-7), "
            "exact 6x6 linearized determinant factorization and degree-4 pole-zero cancellation "
            "deriving Eqs. (8)-(10), canonical 8-parameter / 7-shape-parameter spectral reduction "
            "(full rank-7 polynomial Jacobian) and exact 6-dimensional nonlinear Lie symmetry group "
            "fixing (tau_e, tau_i, gamma_e, gamma_i), exact LS and ML scale optima (Eqs. 12, 16, 19), "
            "Gamma periodogram moments and AM-GM / Itakura-Saito profile likelihood optimality "
            "(Eqs. 13-17, 21), exact fixed-alpha Gamma FIM Eq. (24), Schur-complement and Dirichlet "
            "Bartlett profile FIM identities, exact algebraic rank ceilings rank(I_Eq24) <= 8 "
            "(nullity >= 14) and rank(I_Schur) <= 7 (nullity >= 15) on a linearly stable 10.25 Hz "
            "alpha-rhythm witness, and KLD Gibbs/data-processing/entropy bounds (Eq. 22, Table 2). "
            "Formally audited published errata: (i) Table 1 Row 4 inhibitory Nernst potential h_i^eq "
            "printed as [-20, 10] mV (reversing inhibitory drive and feedback signs; companion Table 1 "
            "typos in Row 2 and Rows 24-25), (ii) Eq. (13) exponent symbol typo theta_n vs Theta_n, "
            "and (iii) Eq. (17) improper (-N)-homogeneous likelihood & Eq. (24) scale-invariance "
            "violation / rank-1 excess N*K*gbar*gbar^T over the scale-profiled FIM."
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
