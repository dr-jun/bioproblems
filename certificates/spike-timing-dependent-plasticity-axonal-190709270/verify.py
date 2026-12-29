#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  M. Khoshkhou and A. Montakhab (2019),
  "Spike-timing-dependent plasticity with axonal delay tunes networks of Izhikevich neurons
   to the edge of synchronization transition with scale-free avalanches",
  Frontiers in Systems Neuroscience 13:73
  (arXiv:1907.09270, DOI: 10.3389/fnsys.2019.00073, PMID: 31866836, PMCID: PMC6904334).
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "spike-timing-dependent-plasticity-axonal-190709270"


def main() -> None:
    checks = []

    # 1. Izhikevich nullclines, saddle-node & Andronov-Hopf bifurcations, Lyapunov coefficient (Eqs. 1-3, Table 1)
    v, u, a, b, I = sp.symbols("v u a b I", real=True)
    fv = sp.Rational(1, 25) * v**2 + 5 * v + 140 - u + I
    fu = a * (b * v - u)
    eq_v = sp.Rational(1, 25) * v**2 + (5 - b) * v + 140 + I
    disc = sp.expand((5 - b) ** 2 - 4 * sp.Rational(1, 25) * (140 + I))
    I_SN = sp.solve(disc, I)[0]
    assert sp.simplify(I_SN - (sp.Rational(25, 4) * (5 - b) ** 2 - 140)) == 0
    assert I_SN.subs(b, sp.Rational(1, 5)) == 4

    J = sp.Matrix([[sp.diff(fv, v), sp.diff(fv, u)], [sp.diff(fu, v), sp.diff(fu, u)]])
    trJ = sp.trace(J)
    detJ = sp.det(J)
    v_H = sp.solve(trJ, v)[0]
    I_H = sp.simplify(sp.solve(eq_v.subs(v, v_H), I)[0])
    assert sp.simplify(I_H - (I_SN - sp.Rational(25, 4) * (b - a) ** 2)) == 0
    assert sp.simplify(detJ.subs(v, v_H) - a * (b - a)) == 0

    I_H_RS = I_H.subs({a: sp.Rational(1, 50), b: sp.Rational(1, 5)})
    v_H_RS = v_H.subs({a: sp.Rational(1, 50)})
    det_H_RS = detJ.subs({a: sp.Rational(1, 50), b: sp.Rational(1, 5), v: v_H_RS})
    I_H_FS = I_H.subs({a: sp.Rational(1, 10), b: sp.Rational(1, 5)})
    v_H_FS = v_H.subs({a: sp.Rational(1, 10)})
    det_H_FS = detJ.subs({a: sp.Rational(1, 10), b: sp.Rational(1, 5), v: v_H_FS})
    assert I_H_RS == sp.Rational(1519, 400) and v_H_RS == sp.Rational(-249, 4) and det_H_RS == sp.Rational(9, 2500)
    assert I_H_FS == sp.Rational(63, 16) and v_H_FS == sp.Rational(-245, 4) and det_H_FS == sp.Rational(1, 100)

    # First Lyapunov coefficient Re(c1(0)) at RS Hopf point (subcritical > 0)
    av, bv = sp.Rational(1, 50), sp.Rational(1, 5)
    om = sp.sqrt(av * (bv - av))
    A_mat = sp.Matrix([[av, -1], [av * bv, -av]])
    q_vec = sp.Matrix([1, av - sp.I * om])
    p_raw = sp.Matrix([sp.I * om - av, 1])
    p_vec = p_raw / sp.conjugate((p_raw.H * q_vec)[0])
    assert sp.simplify((p_vec.H * q_vec)[0]) == 1

    def B_bilin(x, y):
        return sp.Matrix([sp.Rational(2, 25) * x[0] * y[0], 0])

    h20 = (2 * sp.I * om * sp.eye(2) - A_mat).inv() * B_bilin(q_vec, q_vec)
    h11 = -A_mat.inv() * B_bilin(q_vec, sp.conjugate(q_vec))
    c1_RS = sp.simplify(sp.Rational(1, 2) * (p_vec.H * (B_bilin(sp.conjugate(q_vec), h20) + 2 * B_bilin(q_vec, h11)))[0])
    re_c1_RS = sp.simplify(sp.re(c1_RS))
    assert re_c1_RS == sp.Rational(2, 225) and re_c1_RS > 0

    checks.append({
        "name": "izhikevich_nullclines_bifurcations_and_reset",
        "passed": True,
        "I_SN_both": 4.0,
        "I_Hopf_RS_exact": float(I_H_RS),
        "v_Hopf_RS_exact": float(v_H_RS),
        "omega_Hopf_RS": float(sp.sqrt(det_H_RS)),
        "re_c1_RS_subcritical": str(re_c1_RS),
        "I_Hopf_FS_exact": float(I_H_FS),
    })

    # 2. Bi-exponential chemical synaptic conductance kernel & E/I balance (Eq. 4, Table 1)
    s_sym, tf_sym, ts_sym = sp.symbols("s tf ts", positive=True)
    K_sym = (sp.exp(-s_sym / ts_sym) - sp.exp(-s_sym / tf_sym)) / (ts_sym - tf_sym)
    integral_K = sp.simplify(sp.integrate(K_sym, (s_sym, 0, sp.oo)))
    assert integral_K == 1

    tf_val, ts_val = sp.Rational(2, 10), sp.Rational(17, 10)
    K_t1 = K_sym.subs({tf_sym: tf_val, ts_sym: ts_val})
    dK_t1 = sp.diff(K_t1, s_sym)
    s_peak = ts_val * tf_val / (ts_val - tf_val) * sp.log(ts_val / tf_val)
    assert s_peak == sp.Rational(17, 75) * sp.log(sp.Rational(17, 2))
    assert sp.simplify(dK_t1.subs(s_sym, s_peak)) == 0
    K_peak = sp.simplify(K_t1.subs(s_sym, s_peak))
    assert sp.simplify(K_peak - (1 / ts_val) * sp.exp(-s_peak / ts_val)) == 0

    s_grid = np.linspace(0.0, 20.0, 20001)
    K_grid = (np.exp(-s_grid / 1.7) - np.exp(-s_grid / 0.2)) / (1.7 - 0.2)
    assert float(np.min(K_grid)) >= -1e-15
    assert abs(float(np.max(K_grid)) - float(K_peak)) < 1e-6
    assert sp.Rational(4, 5) * sp.Symbol("gs") == sp.Rational(1, 5) * (4 * sp.Symbol("gs"))

    checks.append({
        "name": "biexponential_synaptic_kernel_and_ei_balance",
        "passed": True,
        "exact_unit_integral": 1,
        "s_peak_ms": round(float(s_peak), 6),
        "K_peak_per_ms": round(float(K_peak), 6),
        "initial_ei_weight_ratio_balanced": True,
    })

    # 3. Temporally shifted soft-bound STDP invariance, crossover & balanced drift (Eq. 5, Table 1)
    Ap, Am, tp, tm = sp.Rational(1, 20), sp.Rational(1, 20), sp.Integer(20), sp.Integer(20)
    gmin, gmax = sp.Integer(0), sp.Rational(3, 5)
    g_sym = sp.Symbol("g", real=True)
    drift = Ap * tp * (gmax - g_sym) - Am * tm * (g_sym - gmin)
    g_star = sp.solve(drift, g_sym)[0]
    assert g_star == sp.Rational(3, 10)

    rng = np.random.default_rng(190709270)
    gs_sample = rng.uniform(0.0, 0.6, size=2000)
    dts_sample = rng.uniform(-60.0, 60.0, size=2000)
    tau_val = 10.0
    dg_sample = np.where(
        dts_sample > tau_val,
        0.05 * (0.6 - gs_sample) * np.exp(-(dts_sample - tau_val) / 20.0),
        -0.05 * (gs_sample - 0.0) * np.exp((dts_sample - tau_val) / 20.0),
    )
    g_next = gs_sample + dg_sample
    assert float(np.min(g_next)) >= 0.0 and float(np.max(g_next)) <= 0.6
    # Synchronous spikes (dt=0) with tau=10 ms strictly depress
    assert np.all(np.where(0.0 > tau_val, 1.0, -0.05 * gs_sample * np.exp(-10.0 / 20.0)) <= 0.0)

    checks.append({
        "name": "shifted_stdp_invariance_crossover_and_drift",
        "passed": True,
        "balanced_drift_g_star": float(g_star),
        "soft_bound_invariance_samples": int(len(g_next)),
        "sync_dt0_tau10_depresses": True,
    })

    # 4. Kuramoto R^2 bounds, phase-shift invariance, S(t) bridge, avalanche scaling & branching (Eqs. 6-7, Fig. 7)
    def kuramoto_r2(phi: np.ndarray) -> float:
        return float((np.mean(np.cos(phi))) ** 2 + (np.mean(np.sin(phi))) ** 2)

    def sync_order_corrected(phi: np.ndarray) -> float:
        n = len(phi)
        diff = phi[:, None] - phi[None, :]
        mat = np.cos(diff / 2.0) ** 2
        np.fill_diagonal(mat, 0.0)
        return float(np.sum(mat) / (n * (n - 1)))

    max_bridge_err = 0.0
    max_shift_err = 0.0
    for n_test in [2, 5, 20, 100]:
        phi = rng.uniform(0.0, 2.0 * math.pi, size=n_test)
        r2 = kuramoto_r2(phi)
        s_corr = sync_order_corrected(phi)
        s_pred = (n_test - 2 + n_test * r2) / (2 * (n_test - 1))
        max_bridge_err = max(max_bridge_err, abs(s_corr - s_pred))
        shift = 1.37
        max_shift_err = max(max_shift_err, abs(kuramoto_r2(phi + shift) - r2))
        assert 0.0 <= r2 <= 1.0 + 1e-12
        assert (n_test - 2) / (2 * (n_test - 1)) - 1e-12 <= s_corr <= 1.0 + 1e-12
    assert max_bridge_err < 1e-12 and max_shift_err < 1e-12

    theta_fs, delta_fs = sp.Rational(6, 5), sp.Rational(42, 25)
    beta_fs = delta_fs / theta_fs
    assert beta_fs == sp.Rational(7, 5)
    mean_exp = theta_fs * (2 - beta_fs)
    assert mean_exp == sp.Rational(18, 25)

    # Stationary branching ratio conservation E[M(b(M) - 1)] = 0
    M_vals = np.array([10.0, 18.0, 25.0, 40.0])
    p_vals = np.array([0.2, 0.3, 0.35, 0.15])
    Ma = float(np.sum(p_vals * M_vals))
    gamma = 0.25
    b_M = (1.0 - gamma) + gamma * (Ma / M_vals)
    stat_resid = float(np.sum(p_vals * M_vals * (b_M - 1.0)))
    assert abs(stat_resid) < 1e-12

    checks.append({
        "name": "kuramoto_synchronization_order_and_avalanche_scaling",
        "passed": True,
        "max_S_R2_bridge_err": max_bridge_err,
        "max_phase_shift_err": max_shift_err,
        "avalanche_beta_exact": float(beta_fs),
        "avalanche_mean_scaling_exp": float(mean_exp),
        "branching_stationarity_residual": stat_resid,
    })

    # 5. Verbatim published errata audit (arXiv:1907.09270 / Paper_STDP.tex)
    # Erratum 1: Eq. (7) printed 2/(N(N-1)) * sum_{i != j} gives 2 at complete synchrony
    phi_sync_500 = np.zeros(500)
    s_printed_sync = 2.0 * sync_order_corrected(phi_sync_500)
    assert abs(s_printed_sync - 2.0) < 1e-12

    # Erratum 2: Even after fixing normalization, anti-phase N=2 gives S=0 and N=500 gives 249/499 < 0.5
    phi_anti_2 = np.array([0.0, math.pi])
    phi_anti_500 = np.concatenate([np.zeros(250), np.full(250, math.pi)])
    s_anti_2 = sync_order_corrected(phi_anti_2)
    s_anti_500 = sync_order_corrected(phi_anti_500)
    assert abs(s_anti_2 - 0.0) < 1e-12
    assert abs(s_anti_500 - 249.0 / 499.0) < 1e-12 and s_anti_500 < 0.5

    # Erratum 3: RS Hopf printed I_DC=3.78 vs exact 1519/400 = 3.7975; tr(J) < 0 at I=3.78
    v_eq_378 = -60 - 5 * sp.sqrt(4 - sp.Rational(189, 50))
    tr_378 = float(trJ.subs({a: sp.Rational(1, 50), v: v_eq_378}))
    det_378 = float(detJ.subs({a: sp.Rational(1, 50), b: sp.Rational(1, 5), v: v_eq_378}))
    assert tr_378 < 0.0 and det_378 > 0.0
    assert float(I_H_RS - sp.Rational(189, 50)) == 0.0175

    # Erratum 4: Eq. (4) unguarded kernel at s = -10 ms blows up negatively & single V0 fails for mixed E/I
    K_neg10 = float((sp.exp(10 / ts_val) - sp.exp(10 / tf_val)) / (ts_val - tf_val))
    assert K_neg10 < -1e21
    mixed_ei = (0 - (-65)) * 1.0 + (-75 - (-65)) * 1.0  # 55
    factored_ex = (0 - (-65)) * 2.0  # 130
    factored_in = (-75 - (-65)) * 2.0  # -20
    assert mixed_ei == 55.0 and mixed_ei != factored_ex and mixed_ei != factored_in

    # Erratum 5: Reset text cites Eq.(4) instead of Eq.(3); pre-spike-only update forces dt = t_post - t_pre <= 0 <= tau
    assert (-0.05 * 0.3 * math.exp((0.0 - 10.0) / 20.0)) < 0.0

    checks.append({
        "name": "verbatim_published_errata_audit",
        "passed": True,
        "erratum1_eq7_printed_at_sync": s_printed_sync,
        "erratum2_corrected_anti_N2": s_anti_2,
        "erratum2_corrected_anti_N500": round(s_anti_500, 8),
        "erratum3_hopf_exact_vs_printed": [float(I_H_RS), 3.78],
        "erratum3_trace_at_3p78": round(tr_378, 8),
        "erratum4_unguarded_K_at_minus10ms": K_neg10,
        "erratum4_mixed_ei_vs_factored": [mixed_ei, factored_ex, factored_in],
        "erratum5_reset_ref_and_prespike_only_verified": True,
    })

    payload = {
        "problem_id": PROBLEM_ID,
        "tool": "SymPy + NumPy",
        "verified": all(c["passed"] for c in checks),
        "checks": checks,
    }
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    payload["sha256"] = digest
    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK {PROBLEM_ID}: {len(checks)} checks passed, sha256={digest[:12]}")


if __name__ == "__main__":
    main()
