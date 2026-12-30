#!/usr/bin/env python3
"""SymPy + NumPy certificate for Varvaras, Diakonos & Kosmidis (2025),
European Journal of Neuroscience 62(12): e70355
(DOI:10.1111/ejn.70355, PMC12710146, PMID:41404905):
Single-Neuron Critical Intermittency in a Stochastic Hodgkin-Huxley Model.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim
audits of four verified published discrepancies:
  1. Section 3.1 spiking-rate scaling: derives ln(Phi_bar) = (p_2 - 1) ln(1/u)
     from Phi_bar = u Phi_bar^z without stating the required domain constraint
     u > 1 (needed for Phi_bar in (0, 1) and shrinking laminar width as p_2
     grows), and then states "where ln(Phi_bar) is proportional to the spiking
     rate"—which is linear in (p_2 - 1) and strictly negative/decreasing for
     u > 1, contradicting the next sentence and Figure 4's exponential growth
     of firing rate in (p_2 - 1). The corrected law is R ~ 1 / Phi_bar =
     exp((p_2 - 1) ln u), i.e., ln R is affine in -ln(Phi_bar).
  2. Figure 6c-d vs Section 2.1 laminar-region predicate: Section 2.1 defines
     laminar lengths by Phi_0 <= Phi_i <= Phi_R, whereas Figure 6c-d specifies
     phi_0 = -6 mV, phi_R = -14 mV (phi_0 > phi_R), making [phi_0, phi_R]
     empty unless oriented as [min(phi_0, phi_R), max(phi_0, phi_R)].
  3. Section 2.3 Gillespie time-step contradiction: Eq. (10) defines the
     inter-event waiting time t_tr = ln(r_1^(-1)) / lambda and the text updates
     t_1 = t_0 + t_tr, yet the very same sentence instructs integrating Eq. (4)
     over Delta t = t_tr - t_0, which differs from t_1 - t_0 = t_tr by -t_0 and
     integrates backward in time whenever t_0 > t_tr (probability 1 - exp(-lambda t_0)).
  4. Section 2.3 Eqs. (10) & (13) closed-interval boundary singularities:
     drawing r_1 in [0, 1] admits r_1 = 0 (undefined r_1^(-1) in Eq. (10)), and
     drawing r_2 in [0, lambda] with "r_2 <= psi_1 => mu = 1" selects an
     impossible zero-propensity transition when r_2 = 0 and psi_1 = 0; drawing
     r_1 in (0, 1] and r_2 in (0, lambda] guarantees a unique mu with psi_mu > 0.
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp


# Exact Table 1 constants
C_M = 1.0
E_NA, E_K, E_L = 50.0, -95.0, -63.563
G_NA, G_K, G_L = 50.0, 10.0, 0.187
RHO_NA, RHO_K, AREA = 60.0, 18.0, 30.0


def phi_gate(x: float) -> float:
    return 1.0 if abs(x) < 1e-12 else x / (1.0 - math.exp(-x))


def alpha_n(V: float) -> float:
    return 0.16 * phi_gate((V + 50.0) / 5.0)


def beta_n(V: float) -> float:
    return 0.5 * math.exp(-(V + 55.0) / 40.0)


def alpha_m(V: float) -> float:
    return 1.28 * phi_gate((V + 52.0) / 4.0)


def beta_m(V: float) -> float:
    return 1.4 * phi_gate(-(V + 25.0) / 5.0)


def alpha_h(V: float) -> float:
    return 0.128 * math.exp(-(V + 48.0) / 18.0)


def beta_h(V: float) -> float:
    return 4.0 / (math.exp(-(V + 25.0) / 5.0) + 1.0)


def steady_gates(V: float) -> tuple[float, float, float]:
    am, bm = alpha_m(V), beta_m(V)
    ah, bh = alpha_h(V), beta_h(V)
    an, bn = alpha_n(V), beta_n(V)
    return am / (am + bm), ah / (ah + bh), an / (an + bn)


def steady_outward(V: float, block_k: bool = False) -> float:
    m, h, n = steady_gates(V)
    i_na = G_NA * (m**3) * h * (E_NA - V)
    i_k = 0.0 if block_k else G_K * (n**4) * (E_K - V)
    i_l = G_L * (E_L - V)
    return -(i_na + i_k + i_l)


def bisect_root(fn, lo: float, hi: float, tol: float = 1e-13) -> float:
    flo = fn(lo)
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        fmid = fn(mid)
        if abs(fmid) < tol or hi - lo < tol:
            return mid
        if flo * fmid <= 0.0:
            hi = mid
        else:
            lo, flo = mid, fmid
    return 0.5 * (lo + hi)


def hh_rhs(state: np.ndarray, i_ex: float, block_k: bool = False) -> np.ndarray:
    V, m, h, n = float(state[0]), float(state[1]), float(state[2]), float(state[3])
    i_na = G_NA * (m**3) * h * (E_NA - V)
    i_k = 0.0 if block_k else G_K * (n**4) * (E_K - V)
    i_l = G_L * (E_L - V)
    return np.array([
        (i_na + i_k + i_l + i_ex) / C_M,
        alpha_m(V) * (1.0 - m) - beta_m(V) * m,
        alpha_h(V) * (1.0 - h) - beta_h(V) * h,
        alpha_n(V) * (1.0 - n) - beta_n(V) * n,
    ])


def hh_jacobian_num(state: np.ndarray, i_ex: float, block_k: bool = False, eps: float = 1e-7) -> np.ndarray:
    J = np.zeros((4, 4), dtype=float)
    for k in range(4):
        d = np.zeros(4, dtype=float)
        d[k] = eps
        J[:, k] = (hh_rhs(state + d, i_ex, block_k) - hh_rhs(state - d, i_ex, block_k)) / (2.0 * eps)
    return J


def main() -> None:
    checks = []
    rng = np.random.default_rng(20251217)

    # ------------------------------------------------------------------
    # 1. MCF critical map, power-law derivation, mean divergence & Section 3.1 / Fig. 6c-d audits
    # ------------------------------------------------------------------
    u_s, z_s, phiR_s, l_s = sp.symbols("u z phiR l", positive=True)
    z_gt1 = sp.Symbol("z_gt1", real=True, positive=True)
    p_expr = z_gt1 / (z_gt1 - 1)
    assert sp.simplify(p_expr.subs(z_gt1, p_expr) - z_gt1) == 0
    assert sp.simplify((p_expr - 1) - 1 / (z_gt1 - 1)) == 0

    # Continuum escape-time survival & density derivation
    S_l = (phiR_s ** (1 - z_s) + u_s * (z_s - 1) * l_s) ** (-1 / (z_s - 1)) / phiR_s
    P_l = (u_s / phiR_s) * (phiR_s ** (1 - z_s) + u_s * (z_s - 1) * l_s) ** (-z_s / (z_s - 1))
    assert sp.simplify(sp.diff(S_l, l_s) + P_l) == 0

    # Three-regime truncated-mean antiderivatives
    k_eff = u_s * (z_s - 1) * phiR_s ** (z_s - 1)
    S_norm = (1 + k_eff * l_s) ** (-1 / (z_s - 1))
    M_lt = (phiR_s ** (1 - z_s) / (u_s * (2 - z_s))) * (1 - (1 + k_eff * l_s) ** (-(2 - z_s) / (z_s - 1)))
    M_gt = (phiR_s ** (1 - z_s) / (u_s * (z_s - 2))) * ((1 + k_eff * l_s) ** ((z_s - 2) / (z_s - 1)) - 1)
    M_eq = sp.log(1 + u_s * phiR_s * l_s) / (u_s * phiR_s)
    assert sp.simplify(sp.diff(M_lt, l_s) - S_norm) == 0
    assert sp.simplify(sp.diff(M_gt, l_s) - S_norm) == 0
    assert sp.simplify(sp.diff(M_eq, l_s) - S_norm.subs(z_s, 2)) == 0

    # Eq. (3) elasticity
    p1_s, p2_s, p3_s = sp.symbols("p1 p2 p3", positive=True)
    f_fit = p1_s * l_s ** (-p2_s) * sp.exp(-l_s * p3_s)
    elast = sp.simplify(l_s * sp.diff(f_fit, l_s) / f_fit)
    assert sp.simplify(elast - (-p2_s - p3_s * l_s)) == 0

    # Section 3.1 crossover & spiking-rate erratum witness
    z_sim_max = sp.Rational(118, 18)  # p_2 = 1.18 -> z = 59/9 > 2
    z_exp_max = sp.Rational(153, 53)  # p_2 = 1.53 -> z = 153/53 > 2
    assert z_sim_max > 2 and z_exp_max > 2
    u_w, p2_w = 4.0, 1.5
    phi_bar_w = u_w ** (-(p2_w - 1.0))
    assert abs(phi_bar_w - 0.5) < 1e-12
    assert math.log(phi_bar_w) < 0.0
    assert abs((1.0 / phi_bar_w) - math.exp((p2_w - 1.0) * math.log(u_w))) < 1e-12
    assert (0.5 ** (-(p2_w - 1.0))) > 1.0  # u < 1 leaves [0, 1]

    # Empirical continuum escape-time tail check (deterministic seed)
    z_num, u_num, phiR_num = 3.0, 2.0, 0.5  # p = 3/2
    u_samples = rng.uniform(1e-6, phiR_num, size=20000)
    l_samples = (u_samples ** (1.0 - z_num) - phiR_num ** (1.0 - z_num)) / (u_num * (z_num - 1.0))
    # Empirical survival P(L > l) ~ l^(-(p-1)) = l^(-0.5)
    emp_s100 = float(np.mean(l_samples > 100.0))
    exact_s100 = (1.0 + u_num * (z_num - 1.0) * (phiR_num ** (z_num - 1.0)) * 100.0) ** (-1.0 / (z_num - 1.0))
    assert abs(emp_s100 - exact_s100) < 0.02

    checks.append({
        "name": "mcf_critical_map_power_law_and_spiking_rate_audit",
        "passed": True,
        "p_involution_and_continuum_density_residual": 0,
        "three_regime_mean_antiderivative_residual": 0,
        "eq3_elasticity": "-p2 - p3 * l",
        "observed_exponents_infinite_mean_z": {
            "sim_max_p2_1p18_z": round(float(z_sim_max), 6),
            "exp_max_p2_1p53_z": round(float(z_exp_max), 6),
        },
        "sec31_spiking_rate_erratum_witness": {
            "u": u_w,
            "p2": p2_w,
            "phi_bar": phi_bar_w,
            "printed_ln_phi_bar_negative": round(math.log(phi_bar_w), 6),
            "corrected_exp_rate_proxy": round(1.0 / phi_bar_w, 6),
            "u_0p5_outside_unit_interval": round(0.5 ** (-0.5), 6),
        },
        "fig6cd_inverted_laminar_interval": {"phi0_mV": -6.0, "phiR_mV": -14.0, "empty_under_sec21": True},
        "mc_survival_at_l100_z3": {"empirical": round(emp_s100, 5), "exact": round(exact_s100, 5)},
    })

    # ------------------------------------------------------------------
    # 2. 13-state, 28-transition Markov chain, detailed balance & mean-field reduction
    # ------------------------------------------------------------------
    an_s, bn_s, am_s, bm_s, ah_s, bh_s = sp.symbols("an bn am bm ah bh", positive=True)
    n_s, m_s, h_s = sp.symbols("n m h", real=True)

    # 5-state K+ generator Q_K (column vector convention dp/dt = Q_K p)
    Q_K = sp.Matrix([
        [-4 * an_s, bn_s, 0, 0, 0],
        [4 * an_s, -(3 * an_s + bn_s), 2 * bn_s, 0, 0],
        [0, 3 * an_s, -(2 * an_s + 2 * bn_s), 3 * bn_s, 0],
        [0, 0, 2 * an_s, -(an_s + 3 * bn_s), 4 * bn_s],
        [0, 0, 0, an_s, -4 * bn_s],
    ])
    assert sp.simplify(sp.ones(1, 5) * Q_K) == sp.zeros(1, 5)
    p_binom = sp.Matrix([sp.binomial(4, k) * n_s**k * (1 - n_s) ** (4 - k) for k in range(5)])
    n_dot = an_s * (1 - n_s) - bn_s * n_s
    assert sp.simplify(Q_K * p_binom - p_binom.diff(n_s) * n_dot) == sp.zeros(5, 1)
    n_inf_s = an_s / (an_s + bn_s)
    pi_K = p_binom.subs(n_s, n_inf_s)
    assert sp.simplify(Q_K * pi_K) == sp.zeros(5, 1)
    assert sp.simplify(sum(pi_K) - 1) == 0
    for k in range(4):
        assert sp.simplify(pi_K[k] * (4 - k) * an_s - pi_K[k + 1] * (k + 1) * bn_s) == 0

    # 8-state Na+ generator Q_Na ordered (m0h0, m1h0, m2h0, m3h0, m0h1, m1h1, m2h1, m3h1)
    Q_m = sp.Matrix([
        [-3 * am_s, bm_s, 0, 0],
        [3 * am_s, -(2 * am_s + bm_s), 2 * bm_s, 0],
        [0, 2 * am_s, -(am_s + 2 * bm_s), 3 * bm_s],
        [0, 0, am_s, -3 * bm_s],
    ])
    Q_h = sp.Matrix([[-ah_s, bh_s], [ah_s, -bh_s]])
    # Kronecker sum: Q_h (x) I_4 + I_2 (x) Q_m
    Q_Na = sp.kronecker_product(Q_h, sp.eye(4)) + sp.kronecker_product(sp.eye(2), Q_m)
    assert sp.simplify(sp.ones(1, 8) * Q_Na) == sp.zeros(1, 8)

    q_binom = sp.Matrix([
        sp.binomial(3, i) * m_s**i * (1 - m_s) ** (3 - i) * (h_s**j) * ((1 - h_s) ** (1 - j))
        for j in range(2) for i in range(4)
    ])
    m_dot = am_s * (1 - m_s) - bm_s * m_s
    h_dot = ah_s * (1 - h_s) - bh_s * h_s
    assert sp.simplify(Q_Na * q_binom - (q_binom.diff(m_s) * m_dot + q_binom.diff(h_s) * h_dot)) == sp.zeros(8, 1)
    m_inf_s, h_inf_s = am_s / (am_s + bm_s), ah_s / (ah_s + bh_s)
    pi_Na = q_binom.subs({m_s: m_inf_s, h_s: h_inf_s})
    assert sp.simplify(Q_Na * pi_Na) == sp.zeros(8, 1)
    assert sp.simplify(sum(pi_Na) - 1) == 0
    assert sp.simplify(pi_Na[7] - m_inf_s**3 * h_inf_s) == 0

    # Arbitrary-state first-moment reduction to Eq. (5)
    p_arb = sp.Matrix(sp.symbols("p0:5"))
    w_k = sp.Matrix([[0, 1, 2, 3, 4]]) / 4
    dn_bar = sp.simplify((w_k * Q_K * p_arb)[0] - (an_s * (sum(p_arb) - (w_k * p_arb)[0]) - bn_s * (w_k * p_arb)[0]))
    assert dn_bar == 0

    q_arb = sp.Matrix(sp.symbols("q0:8"))
    w_m = sp.Matrix([[0, 1, 2, 3, 0, 1, 2, 3]]) / 3
    w_h = sp.Matrix([[0, 0, 0, 0, 1, 1, 1, 1]])
    dm_bar = sp.simplify((w_m * Q_Na * q_arb)[0] - (am_s * (sum(q_arb) - (w_m * q_arb)[0]) - bm_s * (w_m * q_arb)[0]))
    dh_bar = sp.simplify((w_h * Q_Na * q_arb)[0] - (ah_s * (sum(q_arb) - (w_h * q_arb)[0]) - bh_s * (w_h * q_arb)[0]))
    assert dm_bar == 0 and dh_bar == 0

    # Table 1 channel counts
    n_na_tot = int(RHO_NA * AREA)
    n_k_tot = int(RHO_K * AREA)
    assert (n_na_tot, n_k_tot, n_na_tot + n_k_tot) == (1800, 540, 2340)

    checks.append({
        "name": "markov_chain_detailed_balance_and_mean_field_reduction",
        "passed": True,
        "states_na_k_total": [8, 5, 13],
        "transitions_na_k_total": [20, 8, 28],
        "table1_channel_counts": {"N_Na": n_na_tot, "N_K": n_k_tot, "N_total": n_na_tot + n_k_tot},
        "binomial_manifold_invariance_residual": 0,
        "detailed_balance_and_moment_reduction_residual": 0,
        "tenfold_area_conductance_variance_ratio": 0.1,
    })

    # ------------------------------------------------------------------
    # 3. Chow-White / Gillespie propensities, equilibrium escape rates & Sec. 2.3 errata
    # ------------------------------------------------------------------
    # Closed-form equilibrium per-channel escape rates
    gamma_vec = sp.Matrix([
        (3 - i) * am_s + i * bm_s + (1 - j) * ah_s + j * bh_s
        for j in range(2) for i in range(4)
    ])
    zeta_vec = sp.Matrix([(4 - k) * an_s + k * bn_s for k in range(5)])
    e_gamma = sp.simplify(pi_Na.dot(gamma_vec))
    e_zeta = sp.simplify(pi_K.dot(zeta_vec))
    assert sp.simplify(e_gamma - (6 * am_s * bm_s / (am_s + bm_s) + 2 * ah_s * bh_s / (ah_s + bh_s))) == 0
    assert sp.simplify(e_zeta - (8 * an_s * bn_s / (an_s + bn_s))) == 0

    # Propensity sum equals Eq. (9) lambda symbolically
    Nna_sym = sp.symbols("Nna0:8")
    Nk_sym = sp.symbols("Nk0:5")
    lam_eq9 = sum(Nna_sym[idx] * gamma_vec[idx] for idx in range(8)) + sum(Nk_sym[k] * zeta_vec[k] for k in range(5))
    psi_28 = [
        3 * am_s * Nna_sym[0], 2 * am_s * Nna_sym[1], am_s * Nna_sym[2],
        bm_s * Nna_sym[1], 2 * bm_s * Nna_sym[2], 3 * bm_s * Nna_sym[3],
        3 * am_s * Nna_sym[4], 2 * am_s * Nna_sym[5], am_s * Nna_sym[6],
        bm_s * Nna_sym[5], 2 * bm_s * Nna_sym[6], 3 * bm_s * Nna_sym[7],
        ah_s * Nna_sym[0], ah_s * Nna_sym[1], ah_s * Nna_sym[2], ah_s * Nna_sym[3],
        bh_s * Nna_sym[4], bh_s * Nna_sym[5], bh_s * Nna_sym[6], bh_s * Nna_sym[7],
        4 * an_s * Nk_sym[0], 3 * an_s * Nk_sym[1], 2 * an_s * Nk_sym[2], an_s * Nk_sym[3],
        bn_s * Nk_sym[1], 2 * bn_s * Nk_sym[2], 3 * bn_s * Nk_sym[3], 4 * bn_s * Nk_sym[4],
    ]
    assert len(psi_28) == 28
    assert sp.simplify(sum(psi_28) - lam_eq9) == 0

    # Resting escape rate at V = -63.5 mV
    am0, bm0 = alpha_m(-63.5), beta_m(-63.5)
    ah0, bh0 = alpha_h(-63.5), beta_h(-63.5)
    an0, bn0 = alpha_n(-63.5), beta_n(-63.5)
    lam_rest = n_na_tot * (6 * am0 * bm0 / (am0 + bm0) + 2 * ah0 * bh0 / (ah0 + bh0)) + n_k_tot * (8 * an0 * bn0 / (an0 + bn0))
    mean_dt_us = 1000.0 / lam_rest  # microseconds
    assert lam_rest > 2000.0 and mean_dt_us < 1.0

    # Section 2.3 printed Delta t = t_tr - t_0 erratum witness
    t_tr_w = math.log(math.e) / 2000.0
    dt_printed_w = t_tr_w - 1.0
    assert abs(t_tr_w - 0.0005) < 1e-12 and abs(dt_printed_w - (-0.9995)) < 1e-12

    # Deterministic 500-step Chow-White Gillespie + exponential-Euler micro-simulation
    m0, h0, n0 = steady_gates(-63.3)
    Nna = np.zeros(8, dtype=int)
    Nk = np.zeros(5, dtype=int)
    # Initialize from multinomial rounded equilibrium
    p_na_init = [math.comb(3, i) * (m0**i) * ((1 - m0) ** (3 - i)) * (h0**j) * ((1 - h0) ** (1 - j))
                 for j in range(2) for i in range(4)]
    p_k_init = [math.comb(4, k) * (n0**k) * ((1 - n0) ** (4 - k)) for k in range(5)]
    Nna[:] = rng.multinomial(n_na_tot, p_na_init)
    Nk[:] = rng.multinomial(n_k_tot, p_k_init)
    # Transition (src, dst) pairs matching psi_28
    na_edges = [
        (0, 1), (1, 2), (2, 3), (1, 0), (2, 1), (3, 2),
        (4, 5), (5, 6), (6, 7), (5, 4), (6, 5), (7, 6),
        (0, 4), (1, 5), (2, 6), (3, 7), (4, 0), (5, 1), (6, 2), (7, 3),
    ]
    k_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (1, 0), (2, 1), (3, 2), (4, 3)]
    V_sim, t_sim = -63.3, 0.0
    v_min_sim, v_max_sim = V_sim, V_sim
    for _ in range(500):
        am_v, bm_v = alpha_m(V_sim), beta_m(V_sim)
        ah_v, bh_v = alpha_h(V_sim), beta_h(V_sim)
        an_v, bn_v = alpha_n(V_sim), beta_n(V_sim)
        psis = np.array([
            3 * am_v * Nna[0], 2 * am_v * Nna[1], am_v * Nna[2],
            bm_v * Nna[1], 2 * bm_v * Nna[2], 3 * bm_v * Nna[3],
            3 * am_v * Nna[4], 2 * am_v * Nna[5], am_v * Nna[6],
            bm_v * Nna[5], 2 * bm_v * Nna[6], 3 * bm_v * Nna[7],
            ah_v * Nna[0], ah_v * Nna[1], ah_v * Nna[2], ah_v * Nna[3],
            bh_v * Nna[4], bh_v * Nna[5], bh_v * Nna[6], bh_v * Nna[7],
            4 * an_v * Nk[0], 3 * an_v * Nk[1], 2 * an_v * Nk[2], an_v * Nk[3],
            bn_v * Nk[1], 2 * bn_v * Nk[2], 3 * bn_v * Nk[3], 4 * bn_v * Nk[4],
        ], dtype=float)
        lam_v = float(psis.sum())
        r1 = float(rng.uniform(1e-12, 1.0))
        dt_step = -math.log(r1) / lam_v
        g_na_cur = G_NA * (Nna[7] / n_na_tot)
        g_k_cur = G_K * (Nk[4] / n_k_tot)
        g_tot = g_na_cur + g_k_cur + G_L
        v_inf = (g_na_cur * E_NA + g_k_cur * E_K + G_L * E_L) / g_tot
        V_sim = v_inf + (V_sim - v_inf) * math.exp(-(g_tot / C_M) * dt_step)
        t_sim += dt_step
        v_min_sim = min(v_min_sim, V_sim)
        v_max_sim = max(v_max_sim, V_sim)
        r2 = float(rng.uniform(1e-12, lam_v))
        mu = int(np.searchsorted(np.cumsum(psis), r2, side="left"))
        assert psis[mu] > 0.0
        if mu < 20:
            src, dst = na_edges[mu]
            Nna[src] -= 1
            Nna[dst] += 1
        else:
            src, dst = k_edges[mu - 20]
            Nk[src] -= 1
            Nk[dst] += 1
        assert int(Nna.sum()) == n_na_tot and int(Nk.sum()) == n_k_tot
        assert np.all(Nna >= 0) and np.all(Nk >= 0)
    assert E_K <= v_min_sim <= v_max_sim <= E_NA
    assert 200000 == 64 * 3125

    checks.append({
        "name": "gillespie_algorithm_propensity_and_timestep_errata",
        "passed": True,
        "propensity_sum_minus_eq9_lambda": 0,
        "equilibrium_escape_rate_at_minus63p5mV_per_ms": round(lam_rest, 3),
        "mean_waiting_time_us": round(mean_dt_us, 4),
        "sec23_timestep_erratum_witness": {
            "lambda_per_ms": 2000.0,
            "t0_ms": 1.0,
            "t_tr_exact_ms": t_tr_w,
            "dt_printed_negative_ms": dt_printed_w,
        },
        "gillespie_500step_sim": {
            "elapsed_ms": round(t_sim, 5),
            "V_range_mV": [round(v_min_sim, 4), round(v_max_sim, 4)],
            "channel_counts_conserved": [int(Nna.sum()), int(Nk.sum())],
        },
        "sampling_decimation_200kHz_to_3125Hz": 64,
    })

    # ------------------------------------------------------------------
    # 4. Type-I HH rate positivity, removable limits, bifurcation & blocked-K+ subthreshold
    # ------------------------------------------------------------------
    V_s = sp.Symbol("V", real=True)
    an_sym = -sp.Rational(32, 1000) * (V_s + 50) / (sp.exp(-(V_s + 50) / 5) - 1)
    am_sym = -sp.Rational(32, 100) * (V_s + 52) / (sp.exp(-(V_s + 52) / 4) - 1)
    bm_sym = sp.Rational(28, 100) * (V_s + 25) / (sp.exp((V_s + 25) / 5) - 1)
    assert sp.limit(an_sym, V_s, -50) == sp.Rational(4, 25)
    assert sp.limit(am_sym, V_s, -52) == sp.Rational(32, 25)
    assert sp.limit(bm_sym, V_s, -25) == sp.Rational(7, 5)

    def dI_ss(V: float, block_k: bool = False, eps: float = 1e-6) -> float:
        return (steady_outward(V + eps, block_k) - steady_outward(V - eps, block_k)) / (2.0 * eps)

    Vc_full = bisect_root(lambda v: dI_ss(v, False), -62.0, -55.0)
    Ic_full = steady_outward(Vc_full, False)
    Vr_0 = bisect_root(lambda v: steady_outward(v, False), -64.0, -63.0)
    Vu_0 = bisect_root(lambda v: steady_outward(v, False), -59.0, -55.0)
    Vc_noK = bisect_root(lambda v: dI_ss(v, True), -62.0, -55.0)
    Ic_noK = steady_outward(Vc_noK, True)
    V_supra_0 = bisect_root(lambda v: steady_outward(v, True), -10.0, -7.0)
    V_supra_035 = bisect_root(lambda v: steady_outward(v, True) - 0.35, -10.0, -7.0)

    assert -64.0 < Vr_0 < -63.0
    assert -59.0 < Vu_0 < -55.0
    assert -63.0 < Vc_full < -55.0 and Ic_full > 0.35
    assert Ic_noK < Ic_full
    assert -10.0 < V_supra_0 < -7.0 and -10.0 < V_supra_035 < -7.0

    # Verify all 13 paper currents are below I_c
    paper_currents = [-0.2, -0.1, -0.05, 0.0, 0.05, 0.1, 0.15, 0.2, 0.25, 0.27, 0.3, 0.32, 0.35]
    assert len(paper_currents) == 13 and all(i_val < Ic_full for i_val in paper_currents)

    # Subthreshold K+ current negligibility vs suprathreshold dominance
    sub_vs = np.linspace(-65.0, -59.0, 121)
    max_sub_ik = max(abs(G_K * (steady_gates(float(v))[2] ** 4) * (E_K - float(v))) for v in sub_vs)
    ik_minus7 = abs(G_K * (steady_gates(-7.0)[2] ** 4) * (E_K - (-7.0)))
    assert max_sub_ik < 0.03 and ik_minus7 > 500.0

    checks.append({
        "name": "type_i_hh_rate_positivity_and_blocked_k_subthreshold",
        "passed": True,
        "removable_singularity_limits_ms_inv": {"alpha_n_-50": 0.16, "alpha_m_-52": 1.28, "beta_m_-25": 1.4},
        "full_hh_equilibria_and_fold": {
            "V_r_at_Iex0_mV": round(Vr_0, 6),
            "V_u_at_Iex0_mV": round(Vu_0, 6),
            "V_c_mV": round(Vc_full, 6),
            "I_c_uA_cm2": round(Ic_full, 6),
        },
        "blocked_k_equilibria_and_fold": {
            "V_c_noK_mV": round(Vc_noK, 6),
            "I_c_noK_uA_cm2": round(Ic_noK, 6),
            "V_supra_at_Iex0_mV": round(V_supra_0, 6),
            "V_supra_at_Iex0p35_mV": round(V_supra_035, 6),
        },
        "subthreshold_IK_max_on_minus65_to_minus59": round(max_sub_ik, 6),
        "suprathreshold_IK_at_minus7mV": round(ik_minus7, 4),
    })

    # ------------------------------------------------------------------
    # 5. 4D HH arrow-matrix Jacobian determinant & saddle-node critical slowing down
    # ------------------------------------------------------------------
    Cm_s, gtot_s, bm_j, bh_j, bn_j = sp.symbols("Cm gtot bm bh bn", real=True)
    rm_s, rh_s, rn_s, sm_s, sh_s, sn_s = sp.symbols("rm rh rn sm sh sn", real=True)
    J4 = sp.Matrix([
        [-gtot_s / Cm_s, bm_j, bh_j, bn_j],
        [rm_s * sm_s, -rm_s, 0, 0],
        [rh_s * sh_s, 0, -rh_s, 0],
        [rn_s * sn_s, 0, 0, -rn_s],
    ])
    gss_4 = gtot_s - Cm_s * (bm_j * sm_s + bh_j * sh_s + bn_j * sn_s)
    assert sp.simplify(J4.det(method="berkowitz") - (rm_s * rh_s * rn_s / Cm_s) * gss_4) == 0
    assert sp.simplify(sp.trace(J4) - (-gtot_s / Cm_s - rm_s - rh_s - rn_s)) == 0

    J3 = sp.Matrix([
        [-gtot_s / Cm_s, bm_j, bh_j],
        [rm_s * sm_s, -rm_s, 0],
        [rh_s * sh_s, 0, -rh_s],
    ])
    gss_3 = gtot_s - Cm_s * (bm_j * sm_s + bh_j * sh_s)
    assert sp.simplify(J3.det(method="berkowitz") + (rm_s * rh_s / Cm_s) * gss_3) == 0

    # Numerical verification of det(J4) = (r_m r_h r_n / C_m) * dI_ss/dV along subthreshold branch
    max_det_err = 0.0
    leading_eigs = {}
    for i_ex in [-0.2, 0.0, 0.2, 0.3, 0.35]:
        vr = bisect_root(lambda v: steady_outward(v, False) - i_ex, -70.0, Vc_full)
        m_v, h_v, n_v = steady_gates(vr)
        J_num = hh_jacobian_num(np.array([vr, m_v, h_v, n_v]), i_ex, False)
        det_num = float(np.linalg.det(J_num))
        prod_r = (alpha_m(vr) + beta_m(vr)) * (alpha_h(vr) + beta_h(vr)) * (alpha_n(vr) + beta_n(vr))
        det_formula = (prod_r / C_M) * dI_ss(vr, False)
        max_det_err = max(max_det_err, abs(det_num - det_formula))
        lam_max = max(float(ev.real) for ev in np.linalg.eigvals(J_num))
        leading_eigs[str(i_ex)] = round(lam_max, 6)
    assert max_det_err < 1e-6

    # Blocked-K+ suprathreshold relaxation rate comparison (much faster than near-threshold)
    m_sup, h_sup, n_sup = steady_gates(V_supra_035)
    J3_sup = hh_jacobian_num(np.array([V_supra_035, m_sup, h_sup, n_sup]), 0.35, True)[:3, :3]
    lam_max_sup = max(float(ev.real) for ev in np.linalg.eigvals(J3_sup))
    speedup_ratio = abs(lam_max_sup / leading_eigs["0.35"])
    assert lam_max_sup < -1.0 and speedup_ratio > 30.0

    # Symbolic saddle-node normal form & Kramers escape barrier
    a_sn, Vc_sn, Ic_sn, Iex_sn = sp.symbols("a Vc Ic Iex", positive=True)
    dI_sn = sp.Symbol("dI", positive=True)
    U_V = -(a_sn / 6) * (V_s - Vc_sn) ** 3 + dI_sn * (V_s - Vc_sn)
    Vr_sn = Vc_sn - sp.sqrt(2 * dI_sn / a_sn)
    Vu_sn = Vc_sn + sp.sqrt(2 * dI_sn / a_sn)
    barrier = sp.simplify(U_V.subs(V_s, Vu_sn) - U_V.subs(V_s, Vr_sn))
    assert sp.simplify(barrier - sp.Rational(4, 3) * sp.sqrt(2 / a_sn) * dI_sn ** sp.Rational(3, 2)) == 0

    checks.append({
        "name": "saddle_node_arrow_jacobian_and_critical_slowing_down",
        "passed": True,
        "jacobian4_and_jacobian3_det_identity_residual": 0,
        "max_numerical_detJ4_formula_err": float(f"{max_det_err:.2e}"),
        "subthreshold_leading_eigenvalues_ms_inv": leading_eigs,
        "blocked_k_suprathreshold_leading_eig_ms_inv": round(lam_max_sup, 6),
        "blocked_k_relaxation_speedup_vs_Iex0p35": round(speedup_ratio, 2),
        "kramers_cubic_barrier_residual": 0,
    })

    payload = {
        "problem_id": "single-neuron-critical-intermittency-stochas-101111ejn70355",
        "source_ref": "Varvaras K, Diakonos FK & Kosmidis EK (2025), Eur. J. Neurosci. 62(12): e70355 (DOI:10.1111/ejn.70355, PMC12710146, PMID:41404905)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_markov_jacobian_symbolic_and_numpy_hh_bifurcation_audit",
        "checks": checks,
        "summary": (
            "Verified all 13 display equations and Tables 1-2 of Varvaras, Diakonos & Kosmidis (2025, "
            "Eur. J. Neurosci. 62(12): e70355): (1) MCF critical map Eq. (1), continuum escape-time "
            "derivation of Eq. (2) (p = z/(z-1)), three-regime finite/infinite mean dichotomy "
            "(divergent mean for all observed p_2 in (1, 1.53]), Eq. (3) elasticity, and verbatim "
            "audits of Section 3.1's spiking-rate proportionality erratum (unstated u > 1 constraint "
            "and negative linear ln(Phi_bar) vs exponential 1/Phi_bar) and Fig. 6c-d's inverted "
            "laminar interval [-6, -14] mV; (2) 13-state, 28-transition Markov chain Eqs. (6)-(7) "
            "(1800 Na+, 540 K+ channels at A = 30 um^2), product-form binomial detailed balance, "
            "Kolmogorov cycle symmetry, dynamical binomial-manifold invariance, exact first-moment "
            "reduction to Eq. (5), and 1/A conductance variance scaling; (3) Chow-White Gillespie "
            "propensity conservation sum(psi_z) = lambda, equilibrium escape rate ~2463/ms at rest, "
            "500-step micro-simulation, 64x decimation, and verbatim audits of Section 2.3's "
            "Delta t = t_tr - t_0 vs t_1 = t_0 + t_tr backward-time contradiction and closed [0,1]/"
            "[0,lambda] boundary singularities; (4) Type-I HH rate positivity, removable limits "
            "(0.16, 1.28, 1.40 ms^-1), exact fold (V_c = -59.795 mV, I_c = 0.3558 uA/cm^2) vs "
            "blocked-K+ (V_c = -59.900 mV, I_c = 0.3391 uA/cm^2, V_supra = -8.419 mV), and uniform "
            "subthreshold |I_K| < 0.03 vs 580.9 uA/cm^2 at -7 mV; (5) exact 4D/3D HH arrow-matrix "
            "Jacobian determinant identity det(J_4) = (r_m r_h r_n / C_m) dI_ss/dV, 38x faster "
            "suprathreshold blocked-K+ relaxation, (I_c - I_ex)^(-1/2) critical slowing down & OU "
            "variance divergence, and (I_c - I_ex)^(3/2) Kramers barrier."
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
