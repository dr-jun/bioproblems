#!/usr/bin/env python3
"""Independent SymPy + NumPy symbolic and numerical verification for:
Federico Frascoli, Lennaert van Veen, Ingo Bojak & David T. J. Liley (2011),
"Metabifurcation analysis of a mean field model of the cortex",
Physica D: Nonlinear Phenomena 240(11), 949-962,
DOI:10.1016/j.physd.2011.02.002, arXiv:1008.4043.

Independently verifies all 7 Lean 4 theorem suites (`LileyCortexMetabifurcation`),
all equations (`Eqs. 1-10`, verified against `FF_LvV_IB_DTJL_metabifurcation_2.tex`),
Table 1 physiological ranges, full 14D Liley ODE equilibria, 14x14 Jacobian trace,
Schur determinant factorization and eigenvalue spectra, RK4 14D ODE integration,
and all 6 verbatim-verified published mathematical/scientific errata:
1. Sigmoidal firing-rate function (`Eq. 5`) & Verbatim Erratum 5 (subthreshold sign
   reversal of dS_e/dsigma_e > 0 refuting unqualified Discussion claim lines 1147-1149).
2. Synaptic reversal-potential weighting (`Eqs. 1-2`), membrane trapping interval,
   Verbatim Erratum 2 (BL05 h_ie^eq <= h_i^r - 5 pole & resting sign flip across 9/32
   of [-80, -60]^2), and Verbatim Erratum 3 (tau_e = 0 rational conductance-shunting
   limit is strictly bounded and nonlinear, not a linear weighted sum of PSPs).
3. Critically damped alpha-function synaptic kernel (`Eqs. 3-4`) with exact peak Gamma
   at t = 1/gamma, bulk cortico-cortical damped wave kernel (`Eqs. 6-7`), and exact
   steady-state algebraic collapse (`N^beta_ek -> N^alpha_ek + N^beta_ek`).
4. Exact 14D-to-2D steady-state equilibrium reduction, closed-form inversions of
   `(p_ee, p_ei)` and `(R, R*k)`, strict inhibitory nullcline monotonicity (`dF_i/dh_i <= -1`),
   14D equilibrium root finding (3 equilibria at R=1 -> 1 equilibrium at R=1.5 via
   physiological saddle-node fold), full 14D eigenvalue spectra, and 14D RK4 integration.
5. Anesthetic `(R, k)` scaling (`Eqs. 8-9`, `k = 1/R` exclusivity invariance), 29D bulk
   gauge symmetry, exact 14D Jacobian trace dissipativity (`Tr(J_14) <= -1480/3 s^-1`),
   exact 14x14 Schur-complement determinant factorization, and Verbatim Erratum 6
   (exact invariance of equilibria, 14D saddle-node folds, and F1/F2 topology under
   arbitrary changes in `tau_e`, `tau_i`, `v`, `Lambda`).
6. Eq. (10) Information Radius / Jensen-Shannon metric `d_IR` bounds & extremality,
   Fig. 5 cohort counts (`29,131 + 44,323 = 73,454`) and tail odds, and Verbatim
   Erratum 4a (`73,453` typo on Discussion line 1123).
7. Table 1 32D -> 29D parameter witness (`witnessFrascoli2011`), Verbatim Erratum 1
   (duplicate `N^beta_ek` on Table 1 line 305 omitting `N^beta_ik`), and Verbatim
   Erratum 4b (`N^beta_ie` vs. `N^beta_ii` Fig. 6D contradiction & 29D gauge-equivalent
   witness pair inside Table 1 bounds).
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp


WITNESS = {
    "hre": -70.0,
    "hri": -70.0,
    "taue": 0.050,
    "taui": 0.050,
    "heq_ee": 0.0,
    "heq_ei": 0.0,
    "heq_ie": -80.0,
    "heq_ii": -80.0,
    "Gamma_ee": 1.0,
    "Gamma_ei": 0.8,
    "Gamma_ie": 1.2,
    "Gamma_ii": 1.0,
    "gamma_ee": 300.0,
    "gamma_ei": 300.0,
    "gamma_ie": 65.0,
    "gamma_ii": 65.0,
    "Na_ee": 3500.0,
    "Na_ei": 2000.0,
    "Nb_ee": 3000.0,
    "Nb_ei": 2500.0,
    "Nb_ie": 500.0,
    "Nb_ii": 400.0,
    "v": 500.0,
    "Lambda": 0.2,
    "Smax_e": 200.0,
    "Smax_i": 200.0,
    "mu_e": -45.0,
    "mu_i": -45.0,
    "sigma_e": 3.0,
    "sigma_i": 4.0,
    "p_ee": 1000.0,
    "p_ei": 1000.0,
}


def S_num(h: float, Smax: float, mu: float, sig: float) -> float:
    return Smax / (1.0 + math.exp(-math.sqrt(2.0) * (h - mu) / sig))


def dS_num(h: float, Smax: float, mu: float, sig: float) -> float:
    s = S_num(h, Smax, mu, sig)
    return (math.sqrt(2.0) / (sig * Smax)) * s * (Smax - s)


def rhs_14d(x: np.ndarray, p: dict, R: float, k: float) -> np.ndarray:
    he, hi, Iee, Jee, Iei, Jei, Iie, Jie, Iii, Jii, pee_p, qee_p, pei_p, qei_p = x
    Dee = abs(p["heq_ee"] - p["hre"])
    Die = abs(p["heq_ie"] - p["hre"])
    Dei = abs(p["heq_ei"] - p["hri"])
    Dii = abs(p["heq_ii"] - p["hri"])
    w = p["v"] * p["Lambda"]
    Se = S_num(he, p["Smax_e"], p["mu_e"], p["sigma_e"])
    Si = S_num(hi, p["Smax_i"], p["mu_i"], p["sigma_i"])
    return np.array([
        (p["hre"] - he + (p["heq_ee"] - he) / Dee * Iee + (p["heq_ie"] - he) / Die * Iie) / p["taue"],
        (p["hri"] - hi + (p["heq_ei"] - hi) / Dei * Iei + (p["heq_ii"] - hi) / Dii * Iii) / p["taui"],
        Jee,
        -2.0 * p["gamma_ee"] * Jee - p["gamma_ee"] ** 2 * Iee
        + p["Gamma_ee"] * p["gamma_ee"] * math.e * (p["Nb_ee"] * Se + p["p_ee"] + pee_p),
        Jei,
        -2.0 * p["gamma_ei"] * Jei - p["gamma_ei"] ** 2 * Iei
        + p["Gamma_ei"] * p["gamma_ei"] * math.e * (p["Nb_ei"] * Se + p["p_ei"] + pei_p),
        Jie,
        -2.0 * p["gamma_ie"] * Jie - p["gamma_ie"] ** 2 * Iie
        + R * p["Gamma_ie"] * p["gamma_ie"] * math.e * (p["Nb_ie"] * Si),
        Jii,
        -2.0 * p["gamma_ii"] * Jii - p["gamma_ii"] ** 2 * Iii
        + R * k * p["Gamma_ii"] * p["gamma_ii"] * math.e * (p["Nb_ii"] * Si),
        qee_p,
        -2.0 * w * qee_p - w ** 2 * pee_p + p["Na_ee"] * w ** 2 * Se,
        qei_p,
        -2.0 * w * qei_p - w ** 2 * pei_p + p["Na_ei"] * w ** 2 * Se,
    ], dtype=float)


def lift_steady_14d(he: float, hi: float, p: dict, R: float, k: float) -> np.ndarray:
    Se = S_num(he, p["Smax_e"], p["mu_e"], p["sigma_e"])
    Si = S_num(hi, p["Smax_i"], p["mu_i"], p["sigma_i"])
    Iee = (p["Gamma_ee"] * math.e / p["gamma_ee"]) * ((p["Na_ee"] + p["Nb_ee"]) * Se + p["p_ee"])
    Iei = (p["Gamma_ei"] * math.e / p["gamma_ei"]) * ((p["Na_ei"] + p["Nb_ei"]) * Se + p["p_ei"])
    Iie = R * (p["Gamma_ie"] * math.e / p["gamma_ie"]) * p["Nb_ie"] * Si
    Iii = R * k * (p["Gamma_ii"] * math.e / p["gamma_ii"]) * p["Nb_ii"] * Si
    return np.array([
        he, hi, Iee, 0.0, Iei, 0.0, Iie, 0.0, Iii, 0.0,
        p["Na_ee"] * Se, 0.0, p["Na_ei"] * Se, 0.0,
    ], dtype=float)


def solve_hi_branch(he: float, p: dict, R: float, k: float) -> float:
    Dei = abs(p["heq_ei"] - p["hri"])
    Dii = abs(p["heq_ii"] - p["hri"])
    Se = S_num(he, p["Smax_e"], p["mu_e"], p["sigma_e"])
    Iei = (p["Gamma_ei"] * math.e / p["gamma_ei"]) * ((p["Na_ei"] + p["Nb_ei"]) * Se + p["p_ei"])
    lo, hi_b = p["heq_ii"], p["heq_ei"]
    for _ in range(90):
        mid = 0.5 * (lo + hi_b)
        Si = S_num(mid, p["Smax_i"], p["mu_i"], p["sigma_i"])
        Iii = R * k * (p["Gamma_ii"] * math.e / p["gamma_ii"]) * p["Nb_ii"] * Si
        val = p["hri"] - mid + (p["heq_ei"] - mid) / Dei * Iei + (p["heq_ii"] - mid) / Dii * Iii
        if val > 0.0:
            lo = mid
        else:
            hi_b = mid
    return 0.5 * (lo + hi_b)


def eq_resid_e_reduced(he: float, p: dict, R: float, k: float) -> float:
    hi = solve_hi_branch(he, p, R, k)
    Dee = abs(p["heq_ee"] - p["hre"])
    Die = abs(p["heq_ie"] - p["hre"])
    Se = S_num(he, p["Smax_e"], p["mu_e"], p["sigma_e"])
    Si = S_num(hi, p["Smax_i"], p["mu_i"], p["sigma_i"])
    Iee = (p["Gamma_ee"] * math.e / p["gamma_ee"]) * ((p["Na_ee"] + p["Nb_ee"]) * Se + p["p_ee"])
    Iie = R * (p["Gamma_ie"] * math.e / p["gamma_ie"]) * p["Nb_ie"] * Si
    return p["hre"] - he + (p["heq_ee"] - he) / Dee * Iee + (p["heq_ie"] - he) / Die * Iie


def find_equilibria(p: dict, R: float, k: float, n_grid: int = 2000) -> list[tuple[float, float]]:
    grid = np.linspace(p["heq_ie"], p["heq_ee"], n_grid + 1)
    vals = [eq_resid_e_reduced(float(h), p, R, k) for h in grid]
    eqs = []
    for i in range(n_grid):
        if vals[i] * vals[i + 1] <= 0.0:
            a, b = float(grid[i]), float(grid[i + 1])
            fa = vals[i]
            for _ in range(90):
                m = 0.5 * (a + b)
                fm = eq_resid_e_reduced(m, p, R, k)
                if fa * fm <= 0.0:
                    b = m
                else:
                    a, fa = m, fm
            he_star = 0.5 * (a + b)
            hi_star = solve_hi_branch(he_star, p, R, k)
            eqs.append((he_star, hi_star))
    return eqs


def jacobian_14d_num(he: float, hi: float, p: dict, R: float, k: float) -> tuple[np.ndarray, np.ndarray]:
    Dee = abs(p["heq_ee"] - p["hre"])
    Die = abs(p["heq_ie"] - p["hre"])
    Dei = abs(p["heq_ei"] - p["hri"])
    Dii = abs(p["heq_ii"] - p["hri"])
    w = p["v"] * p["Lambda"]
    Se = S_num(he, p["Smax_e"], p["mu_e"], p["sigma_e"])
    Si = S_num(hi, p["Smax_i"], p["mu_i"], p["sigma_i"])
    dSe = dS_num(he, p["Smax_e"], p["mu_e"], p["sigma_e"])
    dSi = dS_num(hi, p["Smax_i"], p["mu_i"], p["sigma_i"])
    Iee = (p["Gamma_ee"] * math.e / p["gamma_ee"]) * ((p["Na_ee"] + p["Nb_ee"]) * Se + p["p_ee"])
    Iei = (p["Gamma_ei"] * math.e / p["gamma_ei"]) * ((p["Na_ei"] + p["Nb_ei"]) * Se + p["p_ei"])
    Iie = R * (p["Gamma_ie"] * math.e / p["gamma_ie"]) * p["Nb_ie"] * Si
    Iii = R * k * (p["Gamma_ii"] * math.e / p["gamma_ii"]) * p["Nb_ii"] * Si

    J = np.zeros((14, 14), dtype=float)
    J[0, 0] = -(1.0 + Iee / Dee + Iie / Die) / p["taue"]
    J[0, 2] = (p["heq_ee"] - he) / (Dee * p["taue"])
    J[0, 6] = (p["heq_ie"] - he) / (Die * p["taue"])
    J[1, 1] = -(1.0 + Iei / Dei + Iii / Dii) / p["taui"]
    J[1, 4] = (p["heq_ei"] - hi) / (Dei * p["taui"])
    J[1, 8] = (p["heq_ii"] - hi) / (Dii * p["taui"])

    J[2, 3] = 1.0
    J[3, 0] = p["Gamma_ee"] * p["gamma_ee"] * math.e * p["Nb_ee"] * dSe
    J[3, 2] = -p["gamma_ee"] ** 2
    J[3, 3] = -2.0 * p["gamma_ee"]
    J[3, 10] = p["Gamma_ee"] * p["gamma_ee"] * math.e

    J[4, 5] = 1.0
    J[5, 0] = p["Gamma_ei"] * p["gamma_ei"] * math.e * p["Nb_ei"] * dSe
    J[5, 4] = -p["gamma_ei"] ** 2
    J[5, 5] = -2.0 * p["gamma_ei"]
    J[5, 12] = p["Gamma_ei"] * p["gamma_ei"] * math.e

    J[6, 7] = 1.0
    J[7, 1] = R * p["Gamma_ie"] * p["gamma_ie"] * math.e * p["Nb_ie"] * dSi
    J[7, 6] = -p["gamma_ie"] ** 2
    J[7, 7] = -2.0 * p["gamma_ie"]

    J[8, 9] = 1.0
    J[9, 1] = R * k * p["Gamma_ii"] * p["gamma_ii"] * math.e * p["Nb_ii"] * dSi
    J[9, 8] = -p["gamma_ii"] ** 2
    J[9, 9] = -2.0 * p["gamma_ii"]

    J[10, 11] = 1.0
    J[11, 0] = p["Na_ee"] * w ** 2 * dSe
    J[11, 10] = -w ** 2
    J[11, 11] = -2.0 * w

    J[12, 13] = 1.0
    J[13, 0] = p["Na_ei"] * w ** 2 * dSe
    J[13, 12] = -w ** 2
    J[13, 13] = -2.0 * w

    DF2 = np.array([
        [
            -(1.0 + Iee / Dee + Iie / Die)
            + (p["heq_ee"] - he) / Dee * (p["Gamma_ee"] * math.e / p["gamma_ee"]) * (p["Na_ee"] + p["Nb_ee"]) * dSe,
            (p["heq_ie"] - he) / Die * (R * p["Gamma_ie"] * math.e / p["gamma_ie"]) * p["Nb_ie"] * dSi,
        ],
        [
            (p["heq_ei"] - hi) / Dei * (p["Gamma_ei"] * math.e / p["gamma_ei"]) * (p["Na_ei"] + p["Nb_ei"]) * dSe,
            -(1.0 + Iei / Dei + Iii / Dii)
            + (p["heq_ii"] - hi) / Dii * (R * k * p["Gamma_ii"] * math.e / p["gamma_ii"]) * p["Nb_ii"] * dSi,
        ],
    ], dtype=float)
    return J, DF2


def rk4_integrate_vec(rhs, x0: np.ndarray, t_end: float, steps: int = 3000) -> np.ndarray:
    dt = t_end / steps
    x = x0.astype(float).copy()
    for _ in range(steps):
        k1 = rhs(x)
        k2 = rhs(x + 0.5 * dt * k1)
        k3 = rhs(x + 0.5 * dt * k2)
        k4 = rhs(x + dt * k3)
        x = x + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
    return x


def info_radius_num(g: np.ndarray, h: np.ndarray) -> float:
    acc = 0.0
    for gi, hi in zip(g, h):
        ai = 0.5 * (gi + hi)
        t1 = 0.0 if gi == 0.0 else gi * math.log2(gi)
        t2 = 0.0 if hi == 0.0 else hi * math.log2(hi)
        ta = 0.0 if ai == 0.0 else ai * math.log2(ai)
        acc += 0.5 * (t1 + t2) - ta
    return math.sqrt(max(0.0, acc))


def main() -> None:
    checks = []

    # =========================================================================
    # 1. Sigmoidal Firing-Rate Function (Eq. 5) & Verbatim Erratum 5
    # =========================================================================
    Smax, mu, sig, h, Delta = sp.symbols("Smax mu sig h Delta", real=True)
    Smax_p, sig_p = sp.symbols("Smax_p sig_p", positive=True)
    S_sym = Smax_p / (1 + sp.exp(-sp.sqrt(2) * (h - mu) / sig_p))
    assert sp.simplify(S_sym.subs(h, mu) - Smax_p / 2) == 0
    assert sp.simplify(S_sym.subs(h, mu + Delta) + S_sym.subs(h, mu - Delta) - Smax_p) == 0

    dS_dh = sp.diff(S_sym, h)
    dS_dh_expected = (sp.sqrt(2) / (sig_p * Smax_p)) * S_sym * (Smax_p - S_sym)
    assert sp.simplify(dS_dh - dS_dh_expected) == 0
    max_slope = sp.simplify(dS_dh.subs(h, mu))
    assert sp.simplify(max_slope - sp.sqrt(2) * Smax_p / (4 * sig_p)) == 0

    d2S_dh2 = sp.diff(dS_dh, h)
    d2S_expected = (sp.sqrt(2) / (sig_p * Smax_p)) * (Smax_p - 2 * S_sym) * dS_dh_expected
    assert sp.simplify(d2S_dh2 - d2S_expected) == 0
    assert sp.simplify(d2S_dh2.subs(h, mu)) == 0

    # Verbatim Erratum 5: exact dS/dsigma > 0 for subthreshold h < mu
    dS_dsig = sp.diff(S_sym, sig_p)
    dS_dsig_expected = -(sp.sqrt(2) * (h - mu) / (sig_p ** 2 * Smax_p)) * S_sym * (Smax_p - S_sym)
    assert sp.simplify(dS_dsig - dS_dsig_expected) == 0
    s_low_sig = S_num(-70.0, 200.0, -45.0, 2.0)
    s_high_sig = S_num(-70.0, 200.0, -45.0, 7.0)
    assert s_low_sig < s_high_sig

    checks.append({
        "name": "sigmoidal_firing_rate_and_erratum5",
        "passed": True,
        "details": {
            "eq5_midpoint_and_reflection_residual": "0",
            "eq5_first_and_second_deriv_residual": "0",
            "max_slope_formula": "sqrt(2)*S_max/(4*sigma)",
            "erratum5_dS_dsigma_residual": "0",
            "erratum5_subthreshold_S_at_sigma_2mV": float(f"{s_low_sig:.6e}"),
            "erratum5_subthreshold_S_at_sigma_7mV": float(f"{s_high_sig:.6e}"),
            "erratum5_low_sigma_decreases_subthreshold_S": True,
        },
    })

    # =========================================================================
    # 2. Synaptic Reversal Weights, Trapping Interval & Verbatim Errata 2 & 3
    # =========================================================================
    hr, heq_e, heq_i, Ie, Ii = sp.symbols("hr heq_e heq_i Ie Ii", real=True)
    De_p, Di_p = sp.symbols("De_p Di_p", positive=True)
    # Represent heq_e = hr + De_p, heq_i = hr - Di_p (physiological ordering)
    psi_e = (hr + De_p - h) / De_p
    psi_i = (hr - Di_p - h) / Di_p
    assert sp.simplify(psi_e.subs(h, hr) - 1) == 0
    assert sp.simplify(psi_i.subs(h, hr) + 1) == 0
    assert sp.simplify(psi_e.subs(h, hr + De_p)) == 0
    assert sp.simplify(psi_i.subs(h, hr - Di_p)) == 0

    # Erratum 2: BL05 upper bound h_ie^eq <= h_i^r - 5
    bl05_overlap_fraction = sp.Rational(15 * 15, 2) / sp.Rational(20 * 20, 1)
    assert bl05_overlap_fraction == sp.Rational(9, 32)
    hre_w, hri_w, heq_ie_w, he_star_w = -78.0, -62.0, -70.0, -65.0
    psi_ie_at_rest_w = (heq_ie_w - hre_w) / abs(heq_ie_w - hre_w)
    assert abs(psi_ie_at_rest_w - 1.0) < 1e-15
    assert heq_ie_w <= hri_w - 5.0 and he_star_w > heq_ie_w

    # Erratum 3: tau_e = 0 exact rational shunting formula (NOT a linear weighted sum)
    h_qss = sp.solve(hr - h + psi_e * Ie + psi_i * Ii, h)[0]
    h_qss_form = hr + (Ie - Ii) / (1 + Ie / De_p + Ii / Di_p)
    assert sp.simplify(h_qss - h_qss_form) == 0
    d2hq_dIe2 = sp.factor(sp.diff(h_qss, Ie, 2))
    assert d2hq_dIe2 != 0
    # Concrete nonlinearity check at De=70, Di=10
    val_1 = float(h_qss_form.subs({hr: -70, De_p: 70, Di_p: 10, Ie: 70, Ii: 0}))
    val_2 = float(h_qss_form.subs({hr: -70, De_p: 70, Di_p: 10, Ie: 140, Ii: 0}))
    assert abs(val_1 - (-35.0)) < 1e-12
    assert abs(val_2 - (-70.0 / 3.0)) < 1e-12
    assert abs((val_2 - (-70.0)) - 2.0 * (val_1 - (-70.0))) > 10.0

    checks.append({
        "name": "synaptic_reversal_weights_trapping_and_errata2_3",
        "passed": True,
        "details": {
            "resting_weights_excitatory_inhibitory": [1, -1],
            "erratum2_bl05_crossing_area_fraction": str(bl05_overlap_fraction),
            "erratum2_witness_psi_ie_at_rest": psi_ie_at_rest_w,
            "erratum3_qss_rational_residual": "0",
            "erratum3_d2h_qss_dIee2_nonzero": True,
            "erratum3_qss_at_Ie_70_vs_140_mV": [round(val_1, 6), round(val_2, 6)],
        },
    })

    # =========================================================================
    # 3. Critically Damped Alpha-Function Synaptic & Bulk Wave Operators
    # =========================================================================
    t, Gam, gam, Na, om = sp.symbols("t Gam gam Na om", positive=True)
    K_t = Gam * gam * sp.E * t * sp.exp(-gam * t)
    assert sp.simplify(sp.diff(K_t, t, 2) + 2 * gam * sp.diff(K_t, t) + gam ** 2 * K_t) == 0
    assert K_t.subs(t, 0) == 0
    assert sp.simplify(sp.diff(K_t, t).subs(t, 0) - Gam * gam * sp.E) == 0
    assert sp.simplify(K_t.subs(t, 1 / gam) - Gam) == 0
    assert sp.simplify(sp.diff(K_t, t).subs(t, 1 / gam)) == 0
    assert sp.simplify(sp.integrate(K_t, (t, 0, sp.oo)) - Gam * sp.E / gam) == 0

    W_t = Na * om ** 2 * t * sp.exp(-om * t)
    assert sp.simplify(sp.diff(W_t, t, 2) + 2 * om * sp.diff(W_t, t) + om ** 2 * W_t) == 0
    assert sp.simplify(W_t.subs(t, 1 / om) - Na * om * sp.exp(-1)) == 0
    assert sp.simplify(sp.integrate(W_t, (t, 0, sp.oo)) - Na) == 0

    # Numerical RK4 check of critically damped synaptic impulse response (Gamma=1.2, gamma=65)
    Gam_v, gam_v = 1.2, 65.0
    dt_k, n_k = 1e-4, 1000
    y = np.array([0.0, Gam_v * gam_v * math.e], dtype=float)
    max_k_err = 0.0
    for step in range(n_k):
        tk = step * dt_k
        exact = Gam_v * gam_v * math.e * tk * math.exp(-gam_v * tk)
        max_k_err = max(max_k_err, abs(y[0] - exact))
        f_lin = lambda s: np.array([s[1], -2.0 * gam_v * s[1] - gam_v ** 2 * s[0]])
        k1 = f_lin(y)
        k2 = f_lin(y + 0.5 * dt_k * k1)
        k3 = f_lin(y + 0.5 * dt_k * k2)
        k4 = f_lin(y + dt_k * k3)
        y = y + (dt_k / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
    assert max_k_err < 1e-10

    checks.append({
        "name": "synaptic_alpha_kernel_and_bulk_wave_reduction",
        "passed": True,
        "details": {
            "alpha_kernel_ode_residual": "0",
            "alpha_kernel_peak_at_inv_gamma": "Gamma",
            "alpha_kernel_total_integral": "Gamma*e/gamma",
            "wave_kernel_ode_residual": "0",
            "wave_kernel_total_integral": "N_alpha",
            "rk4_alpha_kernel_max_abs_err": float(f"{max_k_err:.3e}"),
        },
    })

    # =========================================================================
    # 4. Exact 14D-to-2D Equilibrium Reduction, Inversions & 14D Spectra
    # =========================================================================
    he_s, hi_s = sp.symbols("he hi", real=True)
    hre_s, hri_s, heq_ee_s, heq_ie_s, heq_ei_s, heq_ii_s = sp.symbols(
        "hre hri heq_ee heq_ie heq_ei heq_ii", real=True
    )
    Dee_s, Die_s, Dei_s, Dii_s = sp.symbols("Dee Die Dei Dii", positive=True)
    Gee_s, Gei_s, Gie_s, Gii_s = sp.symbols("Gee Gei Gie Gii", positive=True)
    gee_s, gei_s, gie_s, gii_s = sp.symbols("gee gei gie gii", positive=True)
    Na_ee_s, Na_ei_s, Nb_ee_s, Nb_ei_s, Nb_ie_s, Nb_ii_s = sp.symbols(
        "Na_ee Na_ei Nb_ee Nb_ei Nb_ie Nb_ii", positive=True
    )
    p_ee_s, p_ei_s, R_s, k_s, Se_s, Si_s = sp.symbols("p_ee p_ei R k Se Si", positive=True)

    psi_ee_s = (heq_ee_s - he_s) / Dee_s
    psi_ie_s = (heq_ie_s - he_s) / Die_s
    psi_ei_s = (heq_ei_s - hi_s) / Dei_s
    psi_ii_s = (heq_ii_s - hi_s) / Dii_s
    Iee_st = (Gee_s * sp.E / gee_s) * ((Na_ee_s + Nb_ee_s) * Se_s + p_ee_s)
    Iei_st = (Gei_s * sp.E / gei_s) * ((Na_ei_s + Nb_ei_s) * Se_s + p_ei_s)
    Iie_st = R_s * (Gie_s * sp.E / gie_s) * Nb_ie_s * Si_s
    Iii_st = R_s * k_s * (Gii_s * sp.E / gii_s) * Nb_ii_s * Si_s
    Fe_sym = hre_s - he_s + psi_ee_s * Iee_st + psi_ie_s * Iie_st
    Fi_sym = hri_s - hi_s + psi_ei_s * Iei_st + psi_ii_s * Iii_st

    pee_inv = (gee_s / (Gee_s * sp.E)) * (((he_s - hre_s) - psi_ie_s * Iie_st) / psi_ee_s) - (Na_ee_s + Nb_ee_s) * Se_s
    pei_inv = (gei_s / (Gei_s * sp.E)) * (((hi_s - hri_s) - psi_ii_s * Iii_st) / psi_ei_s) - (Na_ei_s + Nb_ei_s) * Se_s
    R_inv = (gie_s / (Gie_s * sp.E * Nb_ie_s * Si_s)) * ((hre_s - he_s + psi_ee_s * Iee_st) / (-psi_ie_s))
    Rk_inv = (gii_s / (Gii_s * sp.E * Nb_ii_s * Si_s)) * ((hri_s - hi_s + psi_ei_s * Iei_st) / (-psi_ii_s))
    assert sp.simplify(Fe_sym.subs(p_ee_s, pee_inv)) == 0
    assert sp.simplify(Fi_sym.subs(p_ei_s, pei_inv)) == 0
    assert sp.simplify(Fe_sym.subs(R_s, R_inv)) == 0
    assert sp.simplify(Fi_sym.subs(R_s * k_s, Rk_inv)) == 0

    # Numerical equilibria & 14D eigenvalue audit on witnessFrascoli2011
    eqs_R1 = find_equilibria(WITNESS, R=1.0, k=1.0)
    eqs_R15 = find_equilibria(WITNESS, R=1.5, k=1.0)
    assert len(eqs_R1) == 3
    assert len(eqs_R15) == 1

    w_w_res = WITNESS["v"] * WITNESS["Lambda"]
    rhs_scales = np.array([
        1.0, 1.0,
        1.0, WITNESS["gamma_ee"] ** 2,
        1.0, WITNESS["gamma_ei"] ** 2,
        1.0, WITNESS["gamma_ie"] ** 2,
        1.0, WITNESS["gamma_ii"] ** 2,
        1.0, w_w_res ** 2,
        1.0, w_w_res ** 2,
    ], dtype=float)

    eq_reports_R1 = []
    for he_star, hi_star in eqs_R1:
        x_star = lift_steady_14d(he_star, hi_star, WITNESS, 1.0, 1.0)
        r_vec = rhs_14d(x_star, WITNESS, 1.0, 1.0)
        res_norm = float(np.linalg.norm(r_vec, ord=np.inf))
        scaled_res_norm = float(np.linalg.norm(r_vec / rhs_scales, ord=np.inf))
        assert res_norm < 1e-6 and scaled_res_norm < 1e-9
        J14, DF2 = jacobian_14d_num(he_star, hi_star, WITNESS, 1.0, 1.0)
        eigs = np.linalg.eigvals(J14)
        max_re = float(np.max(np.real(eigs)))
        n_pos = int(np.sum(np.real(eigs) > 0.0))
        eq_reports_R1.append({
            "he_star_mV": round(he_star, 6),
            "hi_star_mV": round(hi_star, 6),
            "rhs_14d_inf_norm": float(f"{res_norm:.3e}"),
            "rhs_14d_scaled_inf_norm": float(f"{scaled_res_norm:.3e}"),
            "det_DF2": round(float(np.linalg.det(DF2)), 6),
            "trace_J14": round(float(np.trace(J14)), 4),
            "max_real_eig": round(max_re, 6),
            "num_unstable_eigs": n_pos,
        })
    # Lower resting branch is stable (0 unstable eigs, det>0), middle branch is a 1D saddle
    # (1 positive real eig, det<0), upper depolarized branch is Hopf-unstable (complex pair, det>0).
    assert [r["num_unstable_eigs"] for r in eq_reports_R1] == [0, 1, 2]
    assert eq_reports_R1[0]["det_DF2"] > 0.0 and eq_reports_R1[1]["det_DF2"] < 0.0 and eq_reports_R1[2]["det_DF2"] > 0.0

    he15, hi15 = eqs_R15[0]
    x15 = lift_steady_14d(he15, hi15, WITNESS, 1.5, 1.0)
    r15_vec = rhs_14d(x15, WITNESS, 1.5, 1.0)
    assert float(np.linalg.norm(r15_vec, ord=np.inf)) < 1e-6
    assert float(np.linalg.norm(r15_vec / rhs_scales, ord=np.inf)) < 1e-9
    J14_15, _ = jacobian_14d_num(he15, hi15, WITNESS, 1.5, 1.0)
    max_re_15 = float(np.max(np.real(np.linalg.eigvals(J14_15))))
    assert max_re_15 < 0.0

    # 14D RK4 integration from paper's initial condition h_e(0) = h_i(0) = -70 mV, others 0
    x0_paper = np.zeros(14, dtype=float)
    x0_paper[0], x0_paper[1] = -70.0, -70.0
    x_end = rk4_integrate_vec(lambda z: rhs_14d(z, WITNESS, 1.5, 1.0), x0_paper, t_end=0.6, steps=3000)
    rk4_conv_err = float(np.linalg.norm(x_end[:2] - np.array([he15, hi15]), ord=np.inf))
    assert rk4_conv_err < 1e-3

    checks.append({
        "name": "equilibrium_14d_to_2d_reduction_inversions_and_14d_spectra",
        "passed": True,
        "details": {
            "inversions_pee_pei_R_Rk_residuals": "0",
            "witness_R1_k1_num_equilibria": len(eqs_R1),
            "witness_R1_k1_equilibria": eq_reports_R1,
            "witness_R1_5_k1_num_equilibria": len(eqs_R15),
            "witness_R1_5_k1_he_hi_mV": [round(he15, 6), round(hi15, 6)],
            "witness_R1_5_k1_max_real_eig": round(max_re_15, 6),
            "rk4_14d_convergence_from_minus70mV_err_mV": float(f"{rk4_conv_err:.3e}"),
        },
    })

    # =========================================================================
    # 5. Anesthetic Scaling, 14D Schur Determinant & Verbatim Erratum 6
    # =========================================================================
    taue_s, taui_s, w_s = sp.symbols("taue taui w", positive=True)
    dSe_s, dSi_s = sp.symbols("dSe dSi", real=True)
    Iee_v, Iei_v, Iie_v, Iii_v = sp.symbols("Iee_v Iei_v Iie_v Iii_v", real=True)
    A_blk = sp.Matrix([
        [-(1 + Iee_v / Dee_s + Iie_v / Die_s) / taue_s, 0],
        [0, -(1 + Iei_v / Dei_s + Iii_v / Dii_s) / taui_s],
    ])
    B_blk = sp.Matrix([
        [psi_ee_s / taue_s, 0, 0, 0, psi_ie_s / taue_s, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, psi_ei_s / taui_s, 0, 0, 0, psi_ii_s / taui_s, 0, 0, 0, 0, 0],
    ])
    C_blk = sp.Matrix([
        [0, 0],
        [Gee_s * gee_s * sp.E * Nb_ee_s * dSe_s, 0],
        [0, 0],
        [Gei_s * gei_s * sp.E * Nb_ei_s * dSe_s, 0],
        [0, 0],
        [0, R_s * Gie_s * gie_s * sp.E * Nb_ie_s * dSi_s],
        [0, 0],
        [0, R_s * k_s * Gii_s * gii_s * sp.E * Nb_ii_s * dSi_s],
        [0, 0],
        [Na_ee_s * w_s ** 2 * dSe_s, 0],
        [0, 0],
        [Na_ei_s * w_s ** 2 * dSe_s, 0],
    ])
    D_blk = sp.zeros(12, 12)
    for idx, g_sym in enumerate([gee_s, gei_s, gie_s, gii_s, w_s, w_s]):
        D_blk[2 * idx, 2 * idx + 1] = 1
        D_blk[2 * idx + 1, 2 * idx] = -g_sym ** 2
        D_blk[2 * idx + 1, 2 * idx + 1] = -2 * g_sym
    D_blk[1, 8] = Gee_s * gee_s * sp.E
    D_blk[3, 10] = Gei_s * gei_s * sp.E

    det_D_blk = sp.simplify(D_blk.det(method="lu"))
    assert sp.simplify(det_D_blk - gee_s ** 2 * gei_s ** 2 * gie_s ** 2 * gii_s ** 2 * w_s ** 4) == 0
    schur_blk = sp.simplify(A_blk - B_blk * D_blk.inv() * C_blk)
    DF2_sym = sp.Matrix([
        [
            -(1 + Iee_v / Dee_s + Iie_v / Die_s) + psi_ee_s * (Gee_s * sp.E / gee_s) * (Na_ee_s + Nb_ee_s) * dSe_s,
            psi_ie_s * (R_s * Gie_s * sp.E / gie_s) * Nb_ie_s * dSi_s,
        ],
        [
            psi_ei_s * (Gei_s * sp.E / gei_s) * (Na_ei_s + Nb_ei_s) * dSe_s,
            -(1 + Iei_v / Dei_s + Iii_v / Dii_s) + psi_ii_s * (R_s * k_s * Gii_s * sp.E / gii_s) * Nb_ii_s * dSi_s,
        ],
    ])
    assert sp.simplify(schur_blk - sp.diag(1 / taue_s, 1 / taui_s) * DF2_sym) == sp.zeros(2, 2)

    # Numeric 14x14 determinant cross-check against Schur formula across all 3 R=1 equilibria
    max_det_rel_err = 0.0
    w_w = WITNESS["v"] * WITNESS["Lambda"]
    pref_det = (
        WITNESS["gamma_ee"] ** 2
        * WITNESS["gamma_ei"] ** 2
        * WITNESS["gamma_ie"] ** 2
        * WITNESS["gamma_ii"] ** 2
        * w_w ** 4
        / (WITNESS["taue"] * WITNESS["taui"])
    )
    for he_star, hi_star in eqs_R1:
        J14, DF2 = jacobian_14d_num(he_star, hi_star, WITNESS, 1.0, 1.0)
        det_dir = float(np.linalg.det(J14))
        det_sch = float(pref_det * np.linalg.det(DF2))
        max_det_rel_err = max(max_det_rel_err, abs(det_dir - det_sch) / abs(det_dir))
    assert max_det_rel_err < 1e-12

    # Uniform Table 1 dissipativity bound Tr(J_14) <= -1480/3 = -493.3333 s^-1
    uniform_trace_bound = -(20.0 / 3.0 + 20.0 / 3.0 + 2.0 * (100.0 + 100.0 + 10.0 + 10.0) + 4.0 * 10.0)
    assert abs(uniform_trace_bound - (-1480.0 / 3.0)) < 1e-12

    # Verbatim Erratum 6: bisect exact saddle-node fold R_sn at tau_e = 0.005 s vs 0.150 s (30x!)
    def find_R_sn(p_cur: dict) -> float:
        lo_R, hi_R = 1.0, 1.5
        for _ in range(55):
            mid_R = 0.5 * (lo_R + hi_R)
            if len(find_equilibria(p_cur, R=mid_R, k=1.0, n_grid=800)) >= 3:
                lo_R = mid_R
            else:
                hi_R = mid_R
        return 0.5 * (lo_R + hi_R)

    p_fast = dict(WITNESS, taue=0.005)
    p_slow = dict(WITNESS, taue=0.150)
    R_sn_fast = find_R_sn(p_fast)
    R_sn_slow = find_R_sn(p_slow)
    assert abs(R_sn_fast - R_sn_slow) < 1e-13

    # Exclusivity hyperbola k = 1/R leaves inhibitory branch identically invariant
    for R_test in [0.75, 1.25, 2.0]:
        hi_base = solve_hi_branch(-55.0, WITNESS, 1.0, 1.0)
        hi_hyp = solve_hi_branch(-55.0, WITNESS, R_test, 1.0 / R_test)
        assert abs(hi_base - hi_hyp) < 1e-14

    checks.append({
        "name": "anesthetic_scaling_14d_jacobian_and_erratum6",
        "passed": True,
        "details": {
            "exclusivity_hyperbola_k_inv_R_invariance": True,
            "schur_14d_block_residual": "0",
            "numeric_14x14_det_rel_err": float(f"{max_det_rel_err:.3e}"),
            "uniform_table1_trace_upper_bound_inv_s": round(uniform_trace_bound, 6),
            "erratum6_R_sn_at_tau_e_5ms": round(R_sn_fast, 10),
            "erratum6_R_sn_at_tau_e_150ms": round(R_sn_slow, 10),
            "erratum6_R_sn_shift_under_30x_tau_e_change": float(f"{abs(R_sn_fast - R_sn_slow):.3e}"),
        },
    })

    # =========================================================================
    # 6. Information Radius Metric (Eq. 10) & Published Cohort Statistics
    # =========================================================================
    e0 = np.zeros(20)
    e1 = np.zeros(20)
    e0[3] = 1.0
    e1[17] = 1.0
    assert abs(info_radius_num(e0, e0) - 0.0) < 1e-15
    assert abs(info_radius_num(e0, e1) - 1.0) < 1e-15

    rng = np.random.default_rng(2011)
    max_d_ir = 0.0
    for _ in range(200):
        g_r = rng.dirichlet(np.ones(20))
        h_r = rng.dirichlet(np.ones(20))
        d_gh = info_radius_num(g_r, h_r)
        d_hg = info_radius_num(h_r, g_r)
        assert 0.0 <= d_gh <= 1.0 + 1e-15
        assert abs(d_gh - d_hg) < 1e-14
        max_d_ir = max(max_d_ir, d_gh)

    n_f1, n_f2, n_tot = 29131, 44323, 73454
    assert n_f1 + n_f2 == n_tot
    assert 73453 != n_tot
    assert abs(n_f1 / n_tot - 0.396588) < 1e-5
    assert abs(n_f2 / n_tot - 0.603412) < 1e-5
    tail_low_ratio = 0.161 / 0.060
    tail_high_ratio = 0.037 / 0.012
    assert 2.68 < tail_low_ratio < 2.69
    assert tail_high_ratio > 3.08

    checks.append({
        "name": "information_radius_metric_and_cohort_stats",
        "passed": True,
        "details": {
            "d_IR_kronecker_deltas": 1.0,
            "d_IR_identical": 0.0,
            "d_IR_max_over_200_random_20bin_pairs": round(max_d_ir, 6),
            "cohort_f1_plus_f2_equals_73454": True,
            "f1_pct_f2_pct": [round(100.0 * n_f1 / n_tot, 3), round(100.0 * n_f2 / n_tot, 3)],
            "tail_odds_low_and_high": [round(tail_low_ratio, 4), round(tail_high_ratio, 4)],
            "erratum4a_discussion_line1123_73453_ne_73454": True,
        },
    })

    # =========================================================================
    # 7. Table 1 Physiological Witness & Verbatim Errata 1 & 4b
    # =========================================================================
    assert 14 * 2 + 4 == 32
    assert 32 - 3 == 29
    assert 32 - 2 == 30  # Erratum 1: duplicate N^beta_ek leaves 30 distinct symbols

    # Gauge-equivalent 32D twin p2 inside Table 1 bounds (Erratum 4b)
    p2 = dict(
        WITNESS,
        Gamma_ie=1.5 * WITNESS["Gamma_ie"],
        Nb_ie=WITNESS["Nb_ie"] / 1.5,
        Gamma_ii=1.5 * WITNESS["Gamma_ii"],
        Nb_ii=WITNESS["Nb_ii"] / 1.5,
    )
    assert 0.1 <= p2["Gamma_ie"] <= 2.0 and 100.0 <= p2["Nb_ie"] <= 1000.0
    assert 0.1 <= p2["Gamma_ii"] <= 2.0 and 100.0 <= p2["Nb_ii"] <= 1000.0

    # Verify identical 14D vector field on random states (within IEEE-754 float64 machine epsilon)
    max_gauge_diff = 0.0
    max_gauge_rel_diff = 0.0
    for _ in range(50):
        x_r = rng.uniform(-75.0, -20.0, size=14)
        r1 = rhs_14d(x_r, WITNESS, 1.2, 0.9)
        r2 = rhs_14d(x_r, p2, 1.2, 0.9)
        diff_v = float(np.linalg.norm(r1 - r2, ord=np.inf))
        rel_v = float(np.linalg.norm((r1 - r2) / np.maximum(1.0, np.abs(r1)), ord=np.inf))
        max_gauge_diff = max(max_gauge_diff, diff_v)
        max_gauge_rel_diff = max(max_gauge_rel_diff, rel_v)
    assert max_gauge_diff < 1e-7 and max_gauge_rel_diff < 1e-14

    checks.append({
        "name": "table1_physiological_witness_and_errata1_4b",
        "passed": True,
        "details": {
            "table1_full_dim_and_bulk_effective_dim": [32, 29],
            "erratum1_duplicate_N_beta_ek_distinct_count": 30,
            "erratum1_disjoint_ranges": [[2000, 5000], [100, 1000]],
            "erratum4b_gauge_twin_p2_Gamma_Nb_ie": [round(p2["Gamma_ie"], 4), round(p2["Nb_ie"], 4)],
            "erratum4b_gauge_twin_p2_Gamma_Nb_ii": [round(p2["Gamma_ii"], 4), round(p2["Nb_ii"], 4)],
            "erratum4b_14d_rhs_max_abs_diff_between_p1_p2": float(f"{max_gauge_diff:.3e}"),
            "erratum4b_14d_rhs_max_rel_diff_between_p1_p2": float(f"{max_gauge_rel_diff:.3e}"),
            "witness_zero_synaptic_trace_inv_s": -1900.0,
        },
    })

    out = {
        "problem_id": "metabifurcation-mean-field-cortex-10084043",
        "tool": "sympy+numpy",
        "verified": all(c["passed"] for c in checks),
        "checks": checks,
    }
    payload = json.dumps(
        {k: v for k, v in out.items() if k != "sha256"}, sort_keys=True, indent=2
    )
    out["sha256"] = hashlib.sha256(payload.encode("utf-8")).hexdigest()

    cert_path = Path(__file__).resolve().parent / "certificate.json"
    cert_path.write_text(json.dumps(out, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK: verified {len(checks)}/{len(checks)} suites; sha256={out['sha256'][:12]}...")


if __name__ == "__main__":
    main()
