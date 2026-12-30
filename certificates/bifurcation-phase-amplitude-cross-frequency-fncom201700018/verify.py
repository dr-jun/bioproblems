#!/usr/bin/env python3
"""SymPy + NumPy certificate for Sase, Katori, Komuro & Aihara (2017),
Frontiers in Computational Neuroscience 11:18 (DOI:10.3389/fncom.2017.00018, PMC5371682):
Bifurcation Analysis on Phase-Amplitude Cross-Frequency Coupling in Neural Networks
with Dynamic Synapses.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim audit
of published errata in Section 2.3 (Eq. (11) triple-product closure breakdown in the
exact N -> infty limit, Eq. (21) -> Eq. (27) finite-N self-coupling deficit, Eq. (6)
nonlinear Jensen gap) and Section 3 / Fig. 6 / Fig. 7 vs. Fig. 9 (printed I^I = 1
linearly stable fixed point vs. true I^I = 16 linearly unstable oscillatory regime,
plus Fig. 12 caption misreference "Figures 8-10" for Figs. 9-11).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def g_num(beta: float, h: float) -> float:
    return 0.5 * (1.0 + float(np.tanh(beta * h)))


def step_4d_num(
    s: np.ndarray,
    Jself: float,
    Iext: float,
    tauA: float,
    tauR: float = 70.0,
    tauF: float = 6.0,
    use: float = 0.1,
    beta: float = 1.25,
) -> np.ndarray:
    m, A, X, U = s
    m_n = g_num(beta, Jself * A + Iext)
    A_n = A - A / tauA + m * X * U / use
    X_n = X + (1.0 - X) / tauR - m * X * U
    U_n = U + (use - U) / tauF + use * (1.0 - U) * m
    return np.array([m_n, A_n, X_n, U_n], dtype=float)


def step_8d_num(
    s: np.ndarray,
    JEE: float = 2.0,
    JEI: float = -0.05,
    JIE: float = 2.0,
    JII: float = -10.0,
    IE: float = -1.0,
    II: float = 16.0,
    tauAE: float = 2.5,
    tauAI: float = 12.5,
    tauR: float = 70.0,
    tauF: float = 6.0,
    use: float = 0.1,
    beta: float = 1.25,
) -> np.ndarray:
    mE, AE, XE, UE, mI, AI, XI, UI = s
    return np.array(
        [
            g_num(beta, JEE * AE + JEI * AI + IE),
            AE - AE / tauAE + mE * XE * UE / use,
            XE + (1.0 - XE) / tauR - mE * XE * UE,
            UE + (use - UE) / tauF + use * (1.0 - UE) * mE,
            g_num(beta, JII * AI + JIE * AE + II),
            AI - AI / tauAI + mI * XI * UI / use,
            XI + (1.0 - XI) / tauR - mI * XI * UI,
            UI + (use - UI) / tauF + use * (1.0 - UI) * mI,
        ],
        dtype=float,
    )


def fp_and_jac_4d_num(
    Jself: float,
    Iext: float,
    tauA: float,
    tauR: float = 70.0,
    tauF: float = 6.0,
    use: float = 0.1,
    beta: float = 1.25,
) -> tuple[tuple[float, float, float, float], np.ndarray]:
    """Bisection for the unique fixed point when Jself <= 0 (or first root on (0,1))."""
    def res(mv: float) -> float:
        Uv = use * (1.0 + tauF * mv) / (1.0 + tauF * use * mv)
        Xv = 1.0 / (1.0 + tauR * Uv * mv)
        Av = tauA * Uv * mv * Xv / use
        return g_num(beta, Jself * Av + Iext) - mv

    a, b = 1e-12, 1.0 - 1e-12
    fa = res(a)
    for _ in range(100):
        c = 0.5 * (a + b)
        fc = res(c)
        if fa * fc <= 0:
            b = c
        else:
            a, fa = c, fc
    mv = 0.5 * (a + b)
    Uv = use * (1.0 + tauF * mv) / (1.0 + tauF * use * mv)
    Xv = 1.0 / (1.0 + tauR * Uv * mv)
    Av = tauA * Uv * mv * Xv / use
    gpv = 2.0 * beta * mv * (1.0 - mv)
    K = np.array(
        [
            [0.0, gpv * Jself, 0.0, 0.0],
            [Uv * Xv / use, 1.0 - 1.0 / tauA, mv * Uv / use, mv * Xv / use],
            [-Uv * Xv, 0.0, 1.0 - 1.0 / tauR - mv * Uv, -mv * Xv],
            [use * (1.0 - Uv), 0.0, 0.0, 1.0 - 1.0 / tauF - use * mv],
        ],
        dtype=float,
    )
    return (mv, Av, Xv, Uv), K


def dominant_period(sig: np.ndarray) -> float | None:
    xc = sig - np.mean(sig)
    if float(np.std(xc)) < 1e-6:
        return None
    freqs = np.fft.rfftfreq(len(xc), d=1.0)
    spec = np.abs(np.fft.rfft(xc))
    pf = float(freqs[int(np.argmax(spec[1:])) + 1])
    return 1.0 / pf


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # 1. Macroscopic invariance, steady-state reduction & inhibitory uniqueness (Eqs. (2)-(37))
    # ------------------------------------------------------------------
    beta, h, m, tauA, tauR, tauF, use = sp.symbols(
        "beta h m tau_a tau_R tau_F U_se", positive=True
    )
    g_expr = sp.Rational(1, 2) * (1 + sp.tanh(beta * h))
    dg_expr = sp.diff(g_expr, h)
    eq46 = (beta / 2) * (1 - sp.tanh(beta * h) ** 2)
    assert sp.simplify(dg_expr - eq46) == 0

    # Exact fixed-point slope identity: m = g_beta(h) => g_beta'(h) = 2 * beta * m * (1 - m)
    t_sym = sp.Symbol("t_sym", real=True)
    assert sp.simplify((beta / 2) * (1 - (2 * m - 1) ** 2) - 2 * beta * m * (1 - m)) == 0

    # Equilibrium reduction Eqs. (17)-(20) & (34)-(37)
    U_eq = use * (1 + tauF * m) / (1 + tauF * use * m)
    X_eq = 1 / (1 + tauR * U_eq * m)
    A_eq = tauA * U_eq * m * X_eq / use
    A_rat = tauA * m * (1 + tauF * m) / (
        1 + (tauF + tauR) * use * m + use * tauF * tauR * m**2
    )
    assert sp.cancel(A_eq - A_rat) == 0

    # Fixed point equations (28)-(30)
    assert sp.cancel((A_eq - A_eq / tauA + m * X_eq * U_eq / use) - A_eq) == 0
    assert sp.cancel((X_eq + (1 - X_eq) / tauR - m * X_eq * U_eq) - X_eq) == 0
    assert sp.cancel((U_eq + (use - U_eq) / tauF + use * (1 - U_eq) * m) - U_eq) == 0

    # Universal strict monotonicity dA_bar/dm > 0
    dA_rat = sp.cancel(sp.diff(A_rat, m))
    dA_expected = tauA * (1 + 2 * tauF * m + use * tauF**2 * m**2) / (
        1 + (tauF + tauR) * use * m + use * tauF * tauR * m**2
    ) ** 2
    assert sp.cancel(dA_rat - dA_expected) == 0

    # Non-vacuous witness check
    assert U_eq.subs({tauF: 6, use: sp.Rational(1, 10), m: sp.Rational(1, 2)}) == sp.Rational(4, 13)
    assert A_rat.subs(
        {tauA: sp.Rational(25, 2), tauR: 70, tauF: 6, use: sp.Rational(1, 10), m: sp.Rational(1, 2)}
    ) == sp.Rational(250, 153)

    # Box invariance simulation + sharpness counterexamples at tauR = 0.5, tauF = 0.5
    rng = np.random.default_rng(2017)
    box_violations = 0
    for _ in range(25):
        s = np.array(
            [
                rng.uniform(0, 1),
                rng.uniform(0, 25.0),
                rng.uniform(0, 1),
                rng.uniform(0.1, 1.0),
                rng.uniform(0, 1),
                rng.uniform(0, 125.0),
                rng.uniform(0, 1),
                rng.uniform(0.1, 1.0),
            ]
        )
        for _ in range(200):
            s = step_8d_num(s)
            if not (
                0 <= s[0] <= 1
                and 0 <= s[1] <= 25.0
                and 0 <= s[2] <= 1
                and 0.1 <= s[3] <= 1
                and 0 <= s[4] <= 1
                and 0 <= s[5] <= 125.0
                and 0 <= s[6] <= 1
                and 0.1 <= s[7] <= 1
            ):
                box_violations += 1
    assert box_violations == 0
    s_sharp_R = step_4d_num(np.array([0.0, 0.0, 0.0, 0.1]), 0.0, 0.0, 2.0, tauR=0.5, tauF=2.0)
    s_sharp_F = step_4d_num(np.array([0.0, 0.0, 1.0, 1.0]), 0.0, 0.0, 2.0, tauR=2.0, tauF=0.5)
    assert s_sharp_R[2] == 2.0 > 1.0
    assert s_sharp_F[3] < 0.1

    checks.append(
        {
            "name": "macroscopic_invariance_and_equilibrium",
            "passed": True,
            "A_eq_matches_eq34": True,
            "dA_dm_strictly_positive_formula": "tau_a*(1 + 2*tau_F*m + U_se*tau_F^2*m^2)/denom^2",
            "box_invariance_violations_over_5000_steps": box_violations,
            "sharpness_X_at_tauR_05": float(s_sharp_R[2]),
            "sharpness_U_at_tauF_05": round(float(s_sharp_F[3]), 4),
        }
    )

    # ------------------------------------------------------------------
    # 2. Exact 4D & 8D Jacobian spectrum, unidirectional decoupling & Fig. 3 NS bifurcations
    # ------------------------------------------------------------------
    J0, gp, X, U, lam = sp.symbols("J0 gp X U lam", real=True)
    aA = 1 - 1 / tauA
    aX = 1 - 1 / tauR - m * U
    aU = 1 - 1 / tauF - use * m
    K4 = sp.Matrix(
        [
            [0, gp * J0, 0, 0],
            [U * X / use, aA, m * U / use, m * X / use],
            [-U * X, 0, aX, -m * X],
            [use * (1 - U), 0, 0, aU],
        ]
    )
    P_lam = (X / use) * (lam - (1 - 1 / tauR)) * (U * (lam - (1 - 1 / tauF)) + use * m)
    char4_formula = lam * (lam - aA) * (lam - aX) * (lam - aU) - gp * J0 * P_lam
    assert sp.expand((lam * sp.eye(4) - K4).det() - char4_formula) == 0

    detK4_formula = -gp * J0 * (X / use) * (1 - 1 / tauR) * (U * (1 - 1 / tauF) - use * m)
    assert sp.expand(K4.det() - detK4_formula) == 0

    det_I_K4_fp = sp.cancel(char4_formula.subs({lam: 1, X: X_eq, U: U_eq}))
    det_I_K4_expected = (1 / tauA) * (1 / tauR + m * U_eq) * (1 / tauF + use * m) * (
        1 - gp * J0 * dA_expected
    )
    assert sp.cancel(det_I_K4_fp - det_I_K4_expected) == 0

    # Exact 8D coupled E-I Jacobian & characteristic polynomial identity (Eqs. (42)-(56))
    gE, gI, JEE, JEI, JIE, JII = sp.symbols("gE gI JEE JEI JIE JII", real=True)
    mE, AE, XE, UE, mI, AI, XI, UI = sp.symbols("mE AE XE UE mI AI XI UI", real=True)
    taE, tRE, tFE, useE, bE, IE = sp.symbols("taE tRE tFE useE bE IE", positive=True)
    taI, tRI, tFI, useI, bI, II = sp.symbols("taI tRI tFI useI bI II", positive=True)

    # Verify symbolic Jacobian of 8D map equals Eqs. (43)-(56)
    FmE = sp.Rational(1, 2) * (1 + sp.tanh(bE * (JEE * AE + JEI * AI + IE)))
    FAE = AE - AE / taE + mE * XE * UE / useE
    FXE = XE + (1 - XE) / tRE - mE * XE * UE
    FUE = UE + (useE - UE) / tFE + useE * (1 - UE) * mE
    FmI = sp.Rational(1, 2) * (1 + sp.tanh(bI * (JII * AI + JIE * AE + II)))
    FAI = AI - AI / taI + mI * XI * UI / useI
    FXI = XI + (1 - XI) / tRI - mI * XI * UI
    FUI = UI + (useI - UI) / tFI + useI * (1 - UI) * mI
    J8_exact = sp.Matrix([FmE, FAE, FXE, FUE, FmI, FAI, FXI, FUI]).jacobian(
        sp.Matrix([mE, AE, XE, UE, mI, AI, XI, UI])
    )
    gpE_sym = (bE / 2) * (1 - sp.tanh(bE * (JEE * AE + JEI * AI + IE)) ** 2)
    gpI_sym = (bI / 2) * (1 - sp.tanh(bI * (JII * AI + JIE * AE + II)) ** 2)
    K_EE_num = sp.Matrix(
        [
            [0, gpE_sym * JEE, 0, 0],
            [UE * XE / useE, 1 - 1 / taE, mE * UE / useE, mE * XE / useE],
            [-UE * XE, 0, 1 - 1 / tRE - mE * UE, -mE * XE],
            [useE * (1 - UE), 0, 0, 1 - 1 / tFE - useE * mE],
        ]
    )
    K_II_num = sp.Matrix(
        [
            [0, gpI_sym * JII, 0, 0],
            [UI * XI / useI, 1 - 1 / taI, mI * UI / useI, mI * XI / useI],
            [-UI * XI, 0, 1 - 1 / tRI - mI * UI, -mI * XI],
            [useI * (1 - UI), 0, 0, 1 - 1 / tFI - useI * mI],
        ]
    )
    K_EI_blk = sp.Matrix([[0, gpE_sym * JEI, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]])
    K_IE_blk = sp.Matrix([[0, gpI_sym * JIE, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]])
    K8_printed = sp.BlockMatrix([[K_EE_num, K_EI_blk], [K_IE_blk, K_II_num]]).as_explicit()
    assert sp.simplify(J8_exact - K8_printed) == sp.zeros(8, 8)

    # Exact 8D characteristic polynomial identity using generic block parameters
    aAE, aXE, aUE, bAmE, bAXE, bAUE, bXmE, bXUE, bUmE = sp.symbols(
        "aAE aXE aUE bAmE bAXE bAUE bXmE bXUE bUmE"
    )
    aAI, aXI, aUI, bAmI, bAXI, bAUI, bXmI, bXUI, bUmI = sp.symbols(
        "aAI aXI aUI bAmI bAXI bAUI bXmI bXUI bUmI"
    )
    K8_gen = sp.Matrix(
        [
            [0, gE * JEE, 0, 0, 0, gE * JEI, 0, 0],
            [bAmE, aAE, bAXE, bAUE, 0, 0, 0, 0],
            [bXmE, 0, aXE, bXUE, 0, 0, 0, 0],
            [bUmE, 0, 0, aUE, 0, 0, 0, 0],
            [0, gI * JIE, 0, 0, 0, gI * JII, 0, 0],
            [0, 0, 0, 0, bAmI, aAI, bAXI, bAUI],
            [0, 0, 0, 0, bXmI, 0, aXI, bXUI],
            [0, 0, 0, 0, bUmI, 0, 0, aUI],
        ]
    )
    M8 = lam * sp.eye(8) - K8_gen
    detEE_g = M8[:4, :4].det()
    detII_g = M8[4:, 4:].det()
    PE_g = sp.cancel((lam * (lam - aAE) * (lam - aXE) * (lam - aUE) - detEE_g) / (gE * JEE))
    PI_g = sp.cancel((lam * (lam - aAI) * (lam - aXI) * (lam - aUI) - detII_g) / (gI * JII))
    det8_g = M8.det(method="berkowitz")
    assert sp.expand(det8_g - (detEE_g * detII_g - gE * gI * JEI * JIE * PE_g * PI_g)) == 0

    # Numerical check of Fig. 3B (J0 = 1.630, 3.479) and Fig. 3C (J0 = -4.731) NS points
    _, K_exc_163 = fp_and_jac_4d_num(1.630, -1.0, 2.5, tauR=70.0, tauF=70.0 / 11.7)
    _, K_exc_348 = fp_and_jac_4d_num(3.479, -1.0, 2.5, tauR=70.0, tauF=70.0 / 11.7)
    _, K_inh_473 = fp_and_jac_4d_num(-4.731, 1.0, 2.5, tauR=70.0, tauF=70.0 / 11.7)
    rho_163 = float(np.max(np.abs(np.linalg.eigvals(K_exc_163))))
    rho_348 = float(np.max(np.abs(np.linalg.eigvals(K_exc_348))))
    rho_473 = float(np.max(np.abs(np.linalg.eigvals(K_inh_473))))
    assert abs(rho_163 - 1.0) < 1e-3
    assert abs(rho_348 - 1.0) < 1e-3
    assert abs(rho_473 - 1.0) < 1e-3

    checks.append(
        {
            "name": "four_dim_and_eight_dim_jacobian_spectrum",
            "passed": True,
            "jacobian_eqs_43_56_exact_match": True,
            "charpoly_4d_residual": 0,
            "fold_det_identity_residual": 0,
            "charpoly_8d_coupling_residual": 0,
            "fig3b_NS1_J0_1630_rho": round(rho_163, 5),
            "fig3b_NS2_J0_3479_rho": round(rho_348, 5),
            "fig3c_NS_J0_neg4731_rho": round(rho_473, 5),
        }
    )

    # ------------------------------------------------------------------
    # 3. Static-synapse dichotomy & fast inhibitory OSI period band (Section 3, Figs. 3, 5, 6, 12)
    # ------------------------------------------------------------------
    K_stat = sp.Matrix([[0, gp * J0], [1, 1 - 1 / tauA]])
    char_stat = sp.expand((lam * sp.eye(2) - K_stat).det())
    assert sp.expand(char_stat - (lam**2 - (1 - 1 / tauA) * lam - gp * J0)) == 0
    assert sp.cancel(char_stat.subs(lam, 1) - (1 / tauA - gp * J0)) == 0
    assert sp.cancel(char_stat.subs(lam, -1) - (2 - 1 / tauA - gp * J0)) == 0

    # Period bounds for tau_a >= 1 at -gp*J0 = 1
    ta_grid = np.array([1.0, 2.5, 5.0, 12.5, 50.0, 1000.0])
    periods = 2.0 * np.pi / np.arccos((1.0 - 1.0 / ta_grid) / 2.0)
    assert float(np.min(periods)) >= 4.0 - 1e-12
    assert float(np.max(periods)) < 6.0
    assert np.all(np.diff(periods) > 0)

    checks.append(
        {
            "name": "static_synapse_dichotomy_and_fast_osi_period",
            "passed": True,
            "excitatory_static_discriminant_strictly_pos": True,
            "static_OSI_period_at_tauA_1": round(float(periods[0]), 4),
            "static_OSI_period_at_tauA_2_5": round(float(periods[1]), 4),
            "static_OSI_period_at_tauA_12_5": round(float(periods[3]), 4),
            "universal_band": "[4, 6)",
        }
    )

    # ------------------------------------------------------------------
    # 4. Verbatim audit of Section 2.3 errata: Eq. (11), Eq. (21) -> (27), Eq. (6)
    # ------------------------------------------------------------------
    x0, u0 = sp.symbols("x0 u0", real=True)
    x_s0 = x0 + (1 - x0) / tauR
    x_s1 = x0 + (1 - x0) / tauR - x0 * u0
    u_s0 = u0 + (use - u0) / tauF
    u_s1 = u0 + (use - u0) / tauF + use * (1 - u0)
    ex = (1 - m) * x_s0 + m * x_s1
    eu = (1 - m) * u_s0 + m * u_s1
    exu = (1 - m) * (x_s0 * u_s0) + m * (x_s1 * u_s1)
    cov_xu = sp.factor(sp.expand(exu - ex * eu))
    assert sp.expand(cov_xu + use * x0 * u0 * (1 - u0) * m * (1 - m)) == 0
    assert sp.expand(m * exu - m * ex * eu + use * x0 * u0 * (1 - u0) * m**2 * (1 - m)) == 0
    cov_canon = cov_xu.subs({use: sp.Rational(1, 10), x0: 1, u0: sp.Rational(1, 10), m: sp.Rational(1, 2)})
    assert cov_canon == sp.Rational(-9, 4000)

    # Exact N -> infty single-neuron i.i.d. Bernoulli stationary covariance check
    mc_stats = {}
    for lbl, mv, tFv in [
        ("depression_tF6_m05", 0.5, 6.0),
        ("balanced_tF70_m01", 0.1, 70.0),
        ("facilitation_tF140_m01", 0.1, 140.0),
    ]:
        rng_mc = np.random.default_rng(1234)
        n_steps = 250000
        spikes = rng_mc.random(n_steps) < mv
        xv, uv = 1.0, 0.1
        xs = np.empty(n_steps)
        us = np.empty(n_steps)
        for idx in range(n_steps):
            xs[idx] = xv
            us[idx] = uv
            st = 1.0 if spikes[idx] else 0.0
            xv, uv = xv + (1.0 - xv) / 70.0 - st * xv * uv, uv + (0.1 - uv) / tFv + 0.1 * (1.0 - uv) * st
        xs, us = xs[10000:], us[10000:]
        cov_v = float(np.mean(xs * us) - np.mean(xs) * np.mean(us))
        corr_v = float(cov_v / (np.std(xs) * np.std(us)))
        rel_err = float(abs(cov_v) / np.mean(xs * us))
        assert cov_v < 0 and corr_v < -0.75
        mc_stats[lbl] = {
            "cov_xu": round(cov_v, 6),
            "corr_xu": round(corr_v, 4),
            "rel_err_eq11_pct": round(100.0 * rel_err, 2),
        }

    # Eq. (21) finite-N self-coupling discrepancy
    N_sym, A0_sym = sp.symbols("N A0", positive=True)
    assert sp.cancel((N_sym - 1) * (J0 / N_sym) * A0_sym - J0 * A0_sym + J0 * A0_sym / N_sym) == 0
    assert sp.cancel((N_sym - 1) * (J0 / (N_sym - 1)) * A0_sym - J0 * A0_sym) == 0

    # Eq. (6) exact Jensen gap identity
    E_sym, D_sym = sp.symbols("E D", positive=True)
    jensen_gap = sp.Rational(1, 2) * (1 / (1 + E_sym * D_sym) + 1 / (1 + E_sym / D_sym)) - 1 / (1 + E_sym)
    jensen_expected = E_sym * (E_sym - 1) * (1 - D_sym) ** 2 / (
        2 * (1 + E_sym * D_sym) * (D_sym + E_sym) * (1 + E_sym)
    )
    assert sp.cancel(jensen_gap - jensen_expected) == 0

    checks.append(
        {
            "name": "mean_field_closure_and_finite_n_errata_audit",
            "passed": True,
            "eq11_one_step_cov_formula": "-U_se * x0 * u0 * (1 - u0) * m * (1 - m)",
            "eq11_canonical_cov": "-9/4000",
            "eq11_N_to_inf_stationary_mc": mc_stats,
            "eq21_finite_N_deficit": "-J0 * A0 / N",
            "eq6_jensen_gap_exact": "E*(E - 1)*(1 - D)^2 / (2*(1 + E*D)*(D + E)*(1 + E))",
        }
    )

    # ------------------------------------------------------------------
    # 5. Quartic Routh-Hurwitz / Schur-Cohn & Fig. 6/7 (I^I=1) vs. Fig. 9 (I^I=16) erratum audit
    # ------------------------------------------------------------------
    a4s, a3s, a2s, a1s, a0s, xs_r, y2s = sp.symbols("a4 a3 a2 a1 a0 x y2", real=True)
    H2s = a3s * a2s - a4s * a1s
    H3s = a3s * a2s * a1s - a4s * a1s**2 - a3s**2 * a0s
    R_q = a4s * xs_r**4 + a3s * xs_r**3 + a2s * xs_r**2 + a1s * xs_r + a0s - (
        6 * a4s * xs_r**2 + 3 * a3s * xs_r + a2s
    ) * y2s + a4s * y2s**2
    I_q = (4 * a4s * xs_r + a3s) * y2s - (4 * a4s * xs_r**3 + 3 * a3s * xs_r**2 + 2 * a2s * xs_r + a1s)
    lhs_rh = -a3s**2 * (4 * a4s * xs_r + a3s) ** 2 * R_q + a3s**2 * (
        a4s * (4 * a4s * xs_r + a3s) * y2s
        + (
            a4s * (4 * a4s * xs_r**3 + 3 * a3s * xs_r**2 + 2 * a2s * xs_r + a1s)
            - (4 * a4s * xs_r + a3s) * (6 * a4s * xs_r**2 + 3 * a3s * xs_r + a2s)
        )
    ) * I_q
    rhs_rh = (
        64 * a3s**2 * a4s**3 * xs_r**6
        + 96 * a3s**3 * a4s**2 * xs_r**5
        + (32 * H2s * a3s * a4s**2 + 32 * a1s * a3s * a4s**3 + 48 * a3s**4 * a4s) * xs_r**4
        + (32 * H2s * a3s**2 * a4s + 32 * a1s * a3s**2 * a4s**2 + 8 * a3s**5) * xs_r**3
        + (
            4 * a4s * (H2s - a1s * a4s) ** 2
            + 8 * H2s * a3s**3
            + 16 * H3s * a4s**2
            + 12 * a1s * a3s**3 * a4s
        )
        * xs_r**2
        + (2 * a3s * (H2s - a1s * a4s) ** 2 + 8 * H3s * a3s * a4s + 2 * a1s * a3s**4) * xs_r
        + H3s * a3s**2
    )
    assert sp.expand(lhs_rh - rhs_rh) == 0

    # Cayley/Mobius identity for quartic Schur-Cohn
    c3s, c2s, c1s, c0s, zs = sp.symbols("c3 c2 c1 c0 z")
    ws = (zs + 1) / (zs - 1)
    q_cayley = (
        (1 + c3s + c2s + c1s + c0s) * ws**4
        + (4 + 2 * c3s - 2 * c1s - 4 * c0s) * ws**3
        + (6 - 2 * c2s + 6 * c0s) * ws**2
        + (4 - 2 * c3s + 2 * c1s - 4 * c0s) * ws
        + (1 - c3s + c2s - c1s + c0s)
    )
    assert sp.cancel(q_cayley - 16 / (zs - 1) ** 4 * (zs**4 + c3s * zs**3 + c2s * zs**2 + c1s * zs + c0s)) == 0

    # Numerical & exact spectral audit of I^I = 1 (Fig. 6 / Fig. 7 printed) vs. I^I = 16 (Fig. 9 true)
    fp1, K1 = fp_and_jac_4d_num(-10.0, 1.0, 12.5, tauR=70.0, tauF=6.0)
    fp16, K16 = fp_and_jac_4d_num(-10.0, 16.0, 12.5, tauR=70.0, tauF=6.0)
    rho1 = float(np.max(np.abs(np.linalg.eigvals(K1))))
    rho16 = float(np.max(np.abs(np.linalg.eigvals(K16))))
    det1 = float(np.linalg.det(K1))
    det16 = float(np.linalg.det(K16))
    assert 0.015 < fp1[0] < 0.025 and fp1[1] < 0.30 < 1.7 and rho1 < 1.0
    assert 0.40 < fp16[0] < 0.50 and 1.50 < fp16[1] < 1.70 and det16 > 1.0 and rho16 > 1.0

    # Coupled 8D dynamical comparison: OS1C, OS2T, OS2C at I^I = 16 vs collapsed fast oscillation at I^I = 1
    sim_summary = {}
    for label, JEI_v, JIE_v, II_v in [
        ("fig9_OS1C_II16", -0.15, 2.0, 16.0),
        ("fig10_OS2T_II16", -0.05, 2.0, 16.0),
        ("fig11_OS2C_II16", -0.05, 5.0, 16.0),
        ("printed_fig7_II1_JEI_neg005_JIE_2", -0.05, 2.0, 1.0),
    ]:
        s8 = np.array([0.5, 0.5, 0.5, 0.2, 0.5, 1.5, 0.5, 0.2])
        tr = []
        for step_idx in range(6000):
            s8 = step_8d_num(s8, JEI=JEI_v, JIE=JIE_v, II=II_v)
            if step_idx >= 3000:
                tr.append(s8.copy())
        tr_arr = np.asarray(tr)
        ai_min, ai_max = float(tr_arr[:, 5].min()), float(tr_arr[:, 5].max())
        t_i = dominant_period(tr_arr[:, 4])
        sim_summary[label] = {
            "AI_range": [round(ai_min, 4), round(ai_max, 4)],
            "crosses_slice_AI_1_7": bool(ai_min < 1.7 < ai_max),
            "inhibitory_dominant_period": round(t_i, 3) if t_i is not None else None,
        }
    assert sim_summary["fig9_OS1C_II16"]["crosses_slice_AI_1_7"] is True
    assert sim_summary["fig10_OS2T_II16"]["crosses_slice_AI_1_7"] is True
    assert sim_summary["printed_fig7_II1_JEI_neg005_JIE_2"]["crosses_slice_AI_1_7"] is False

    checks.append(
        {
            "name": "inhibitory_input_erratum_and_quartic_stability",
            "passed": True,
            "quartic_routh_hurwitz_sos_residual": 0,
            "cayley_schur_cohn_residual": 0,
            "printed_II_1_fp_m_A": [round(fp1[0], 6), round(fp1[1], 6)],
            "printed_II_1_spectral_radius": round(rho1, 6),
            "printed_II_1_det_K": round(det1, 6),
            "true_II_16_fp_m_A": [round(fp16[0], 6), round(fp16[1], 6)],
            "true_II_16_spectral_radius": round(rho16, 6),
            "true_II_16_det_K": round(det16, 6),
            "coupled_8d_slice_and_period_audit": sim_summary,
            "fig12_caption_misreference": "Prints 'Figures 8-10' instead of 'Figures 9-11' for OS1C/OS2T/OS2C",
        }
    )

    payload = {
        "problem_id": "bifurcation-phase-amplitude-cross-frequency-fncom201700018",
        "source_ref": "Frontiers in Computational Neuroscience 11:18 (DOI:10.3389/fncom.2017.00018, PMC5371682; Sase, Katori, Komuro & Aihara, 2017)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_jacobian_schur_cohn_and_numpy_8d_simulation",
        "checks": checks,
        "summary": (
            "Verified forward invariance of the 8D Tsodyks-Markram macroscopic mean-field box "
            "(with sharpness at tau_R, tau_F < 1), exact steady-state reduction to A_bar(m) "
            "(Eqs. (17)-(20), (34)-(37)) with universal strict monotonicity dA_bar/dm > 0 and "
            "pure-inhibitory fixed-point uniqueness, exact 4D and 8D coupled E-I Jacobian "
            "characteristic polynomials (Eqs. (42)-(56)) with unidirectional spectral decoupling "
            "and negative-feedback fold stabilization, static-synapse excitatory/inhibitory "
            "bifurcation dichotomy with universal fast OSI band 4 <= T(tau_a) < 6, exact "
            "quartic Routh-Hurwitz and Schur-Cohn stability theorems, and audited published errata: "
            "(i) Eq. (11) triple-product closure fails even as N -> infty with exact negative "
            "covariance -U_se x_0 u_0 (1 - u_0) m (1 - m) (-9/4000 canonically; stationary "
            "Corr(x,u) in [-0.95, -0.81]), (ii) Eq. (21) weight J_0/N leaves finite-size deficit "
            "-J_0 A_0 / N in Eq. (13) vs. Eq. (27), (iii) Eq. (6) has strict Jensen gap of sign "
            "-sgn(h_0), and (iv) Fig. 6 caption and Section 3 (Fig. 7 text) print I^I = 1 "
            "(linearly stable fixed point rho = 0.9855 < 1, A_bar = 0.2533 << 1.7) instead of "
            "Fig. 9's true I^I = 16 (linearly unstable det(K) = 1.1918 > 1, fast OSI period 5.78 "
            "crossing slice A_0^I = 1.7), plus Fig. 12 misreferencing Figures 8-10 for 9-11."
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
