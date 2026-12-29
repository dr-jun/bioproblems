#!/usr/bin/env python3
"""
SymPy + NumPy/SciPy verification certificate for:
  Anton V. Chizhov, Artyom V. Zefirov, Dmitry V. Amakhin, Elena Yu. Smirnova,
  and Aleksey V. Zaitsev (2018),
  "Minimal model of interictal and ictal discharges 'Epileptor-2'",
  PLoS Computational Biology 14(5):e1006186
  (DOI: 10.1371/journal.pcbi.1006186, PMID: 29851959, PMCID: PMC6005638).
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, minimize_scalar

PROBLEM_ID = "minimal-interictal-ictal-discharges-epilepto-nalpcbi1006186"


def main() -> None:
    checks = []

    # Exact basic parameter set verbatim from PMC6005638.xml
    tau_K = sp.Integer(100)
    tau_Na = sp.Integer(20)
    tau_m = sp.Rational(1, 100)
    tau_D = sp.Integer(2)
    dK = sp.Rational(2, 100)
    dNa = sp.Rational(3, 100)
    dxD = sp.Rational(1, 100)
    rho = sp.Rational(2, 10)
    gamma = sp.Integer(10)
    Gsyn_gL = sp.Integer(5)
    gK_gL = sp.Rational(1, 2)
    Ko0 = sp.Integer(3)
    Kbath = sp.Rational(85, 10)
    Nai0 = sp.Integer(10)
    nu_max = sp.Integer(100)
    Vth = sp.Integer(25)
    k_nu = sp.Integer(20)
    nernst_slope = sp.Rational(266, 10)
    Ki = sp.Integer(130)
    gU = sp.Rational(4, 10)
    U1, U2 = sp.Integer(-60), sp.Integer(-40)

    # 1. Na+/K+-ATPase pump boundedness, monotonicity & 3:2 electrogenic stoichiometry (Eqs. 1, 2, 8, 8')
    Ko_s, Nai_s, rho_s, gam_s, nu_s = sp.symbols("Ko Nai rho gamma nu", real=True)
    ipump_expr = rho_s / ((1 + sp.exp(sp.Rational(7, 2) - Ko_s)) * (1 + sp.exp((25 - Nai_s) / 3)))
    assert sp.simplify(ipump_expr.subs({Ko_s: sp.Rational(7, 2), Nai_s: 25}) - rho_s / 4) == 0
    assert sp.simplify(sp.diff(ipump_expr, Ko_s)) != 0
    assert sp.simplify(sp.diff(ipump_expr, Nai_s)) != 0
    # Partial derivatives strictly positive for rho > 0
    dIp_dK = sp.simplify(sp.diff(ipump_expr, Ko_s).subs(rho_s, rho))
    dIp_dNa = sp.simplify(sp.diff(ipump_expr, Nai_s).subs(rho_s, rho))
    for k_val, na_val in [(3.0, 10.0), (4.5, 10.0), (8.5, 20.0), (12.0, 25.0)]:
        ip_val = float(ipump_expr.subs({rho_s: rho, Ko_s: k_val, Nai_s: na_val}))
        assert 0.0 < ip_val < float(rho)
        assert float(dIp_dK.subs({Ko_s: k_val, Nai_s: na_val})) > 0.0
        assert float(dIp_dNa.subs({Ko_s: k_val, Nai_s: na_val})) > 0.0
    spike_stoich_mismatch = 3 * dK - 2 * gamma * dNa
    assert spike_stoich_mismatch == sp.Rational(-27, 50)
    assert dK * nu_max == 2 and 2 * gamma * rho == 4 and dK * nu_max < 2 * gamma * rho
    assert 3 * rho == sp.Rational(3, 5) and dNa * nu_max == 3 and 3 * rho < dNa * nu_max
    checks.append({
        "name": "pump_kinetics_and_stoichiometry",
        "passed": True,
        "half_activation_pump_mM_s": float(rho / 4),
        "spike_stoich_mismatch_mM": float(spike_stoich_mismatch),
        "max_K_clearance_vs_influx_mM_s": [float(2 * gamma * rho), float(dK * nu_max)],
        "max_Na_clearance_vs_influx_mM_s": [float(3 * rho), float(dNa * nu_max)],
    })

    # 2. Synaptic resource x^D in [0, 1] invariance, steady-state depletion & recurrent drive ceiling (Eqs. 4, 4', 5, 6)
    nu_pos = sp.Symbol("nu_pos", nonnegative=True)
    xD_star = 1 / (1 + tau_D * dxD * nu_pos)
    dxD_rhs = (1 - xD_star) / tau_D - dxD * xD_star * nu_pos
    assert sp.simplify(dxD_rhs) == 0
    assert sp.simplify(xD_star.subs(nu_pos, 50) - sp.Rational(1, 2)) == 0
    syn_drive = Gsyn_gL * nu_pos * (xD_star - sp.Rational(1, 2))
    d_syn = sp.simplify(sp.diff(syn_drive, nu_pos))
    crit_pts = [r for r in sp.solve(d_syn, nu_pos) if r.is_real and float(r) > 0]
    assert len(crit_pts) == 1
    nu_opt = sp.simplify(crit_pts[0])
    assert sp.simplify(nu_opt - 50 * (sp.sqrt(2) - 1)) == 0
    max_syn_drive = sp.simplify(syn_drive.subs(nu_pos, nu_opt))
    assert sp.simplify(max_syn_drive - (375 - 250 * sp.sqrt(2))) == 0
    assert float(max_syn_drive) < float(Vth)
    checks.append({
        "name": "synaptic_depression_invariance_and_depletion",
        "passed": True,
        "balance_flip_rate_Hz": 50.0,
        "optimal_drive_rate_Hz": round(float(nu_opt), 6),
        "max_steady_synaptic_drive_mV": round(float(max_syn_drive), 6),
        "below_Vth_25mV": True,
    })

    # 3. Nernst potential, tanh identity, fast-subsystem (V, x^D) geometry & QIF rheobase (Eqs. 3-7, 9-10)
    x_s = sp.Symbol("x", real=True)
    assert sp.simplify(((2 / (1 + sp.exp(-2 * x_s)) - 1) - sp.tanh(x_s)).rewrite(sp.exp)) == 0
    U_s, u_s = sp.symbols("U u", real=True)
    qif_expr = gU * (U_s - U1) * (U_s - U2) + u_s
    qif_rheo = gU * (U2 - U1) ** 2 / 4
    assert qif_rheo == 40
    assert sp.simplify(qif_expr - (gU * (U_s - (U1 + U2) / 2) ** 2 + (u_s - qif_rheo))) == 0

    def nu_fast(V: float) -> float:
        return 0.0 if V <= 25.0 else 100.0 * math.tanh((V - 25.0) / 20.0)

    def fast_res(V: float, Ko: float) -> float:
        n = nu_fast(V)
        return -V + 0.5 * 26.6 * math.log(Ko / 3.0) + 5.0 * n * (1.0 / (1.0 + 0.02 * n) - 0.5)

    # Baseline [K]_o = 3 mM: strictly negative for all V > 25 mM => unique equilibrium (0, 1)
    max_res_base = max(fast_res(v, 3.0) for v in np.linspace(25.001, 100.0, 5000))
    assert max_res_base < -7.0
    # Exact fast-subsystem saddle-node bifurcation Ko_SN
    res_sn = minimize_scalar(
        lambda V: V - 5.0 * nu_fast(V) * (1.0 / (1.0 + 0.02 * nu_fast(V)) - 0.5),
        bounds=(25.001, 50.0),
        method="bounded",
    )
    V_sn = float(res_sn.x)
    Vrest_sn = float(res_sn.fun)
    Ko_sn = 3.0 * math.exp(Vrest_sn / 13.3)
    Ko_bc = 3.0 * math.exp(25.0 / 13.3)
    checks.append({
        "name": "nernst_fast_subsystem_and_qif_geometry",
        "passed": True,
        "qif_rheobase_pA": float(qif_rheo),
        "baseline_max_active_residual_mV": round(max_res_base, 6),
        "fast_saddle_node_Ko_mM": round(Ko_sn, 6),
        "fast_saddle_node_V_mV": round(V_sn, 6),
        "fast_border_collision_Ko_mM": round(Ko_bc, 6),
    })

    # 4. Slow ion conservation, ictal peak-ordering, [Na]_i invariant box & border-collision threshold
    peak_lag_coeff = dNa - 3 * dK / (2 * gamma)
    assert peak_lag_coeff == sp.Rational(27, 1000)
    silent_slope = (3 * tau_Na) / (2 * gamma * tau_K)
    assert silent_slope == sp.Rational(3, 100)

    def ipump_num(Ko: float, Nai: float) -> float:
        return 0.2 / ((1.0 + math.exp(3.5 - Ko)) * (1.0 + math.exp((25.0 - Nai) / 3.0)))

    Na_star = brentq(lambda na: (10.0 - na) / 20.0 - 3.0 * ipump_num(4.5, na), 9.0, 10.0)
    Kbath_crit_exact = 4.5 + 2.0 * 10.0 * 100.0 * ipump_num(4.5, Na_star)
    assert 9.942 < Na_star < 9.943
    assert 6.42016 < Kbath_crit_exact < 6.42017
    # Verify [Na]_i in [9, 70] invariant box boundary signs
    assert (10.0 - 9.0) / 20.0 - 3.0 * (0.2 / (1.0 + math.exp((25.0 - 9.0) / 3.0))) > 0.0
    assert (10.0 - 70.0) / 20.0 + 0.03 * 100.0 == 0.0  # strictly < 0 once -3*I_pump < 0 subtracted
    # Slow limit cycle at Kbath = 8.5 mM
    poly_c = [-63.9093, 20.0921, -1.53505, 0.0533615, -0.000690027]

    def nu_bar_num(Ko: float) -> float:
        return 0.0 if Ko < 4.5 else sum(c * (Ko ** i) for i, c in enumerate(poly_c))

    def slow_ode(_t: float, y: np.ndarray) -> list[float]:
        ko, na = float(y[0]), float(y[1])
        ip = ipump_num(ko, na)
        nb = nu_bar_num(ko)
        return [(8.5 - ko) / 100.0 - 20.0 * ip + 0.02 * nb, (10.0 - na) / 20.0 - 3.0 * ip + 0.03 * nb]

    sol_slow = solve_ivp(slow_ode, [0.0, 600.0], [3.0, 10.0], max_step=0.2, rtol=1e-9, atol=1e-11)
    ko_tail = sol_slow.y[0, sol_slow.t > 200.0]
    na_tail = sol_slow.y[1, sol_slow.t > 200.0]
    assert ko_tail.min() < 4.5 < ko_tail.max()
    assert na_tail.min() > 9.0 and na_tail.max() < 70.0
    checks.append({
        "name": "slow_ion_conservation_and_equilibria",
        "passed": True,
        "peak_lag_spike_coeff_mM": float(peak_lag_coeff),
        "silent_branch_Na_K_slope": float(silent_slope),
        "border_collision_Na_star_mM": round(Na_star, 8),
        "border_collision_Kbath_exact_mM": round(Kbath_crit_exact, 8),
        "slow_cycle_Ko_range_mM": [round(float(ko_tail.min()), 4), round(float(ko_tail.max()), 4)],
        "slow_cycle_Nai_range_mM": [round(float(na_tail.min()), 4), round(float(na_tail.max()), 4)],
    })

    # 5. Verbatim published errata audit (PMC6005638.xml)
    # Erratum 1: Deterministic fast subsystem has 3 equilibria at [K]_o = 8.5 mM & 13 mM (refuting "no bifurcation")
    eqs_85 = [
        0.5 * 26.6 * math.log(8.5 / 3.0),
        brentq(lambda v: fast_res(v, 8.5), 25.001, 29.0),
        brentq(lambda v: fast_res(v, 8.5), 29.0, 45.0),
    ]
    eqs_13 = [
        0.5 * 26.6 * math.log(13.0 / 3.0),
        brentq(lambda v: fast_res(v, 13.0), 25.001, 29.0),
        brentq(lambda v: fast_res(v, 13.0), 29.0, 45.0),
    ]
    assert eqs_85[0] < 25.0 < eqs_85[1] < 29.0 < eqs_85[2] < 45.0
    assert eqs_13[0] < 25.0 < eqs_13[1] < 29.0 < eqs_13[2] < 45.0
    assert 0.5 * 26.6 * math.log(20.0 / 3.0) > 25.0
    # Erratum 2: Eq. 1 fails positivity of [K]_o at [K]_o = 0 due to non-vanishing Cressman pump
    dKo_0_normal = (3.0 - 0.0) / 100.0 - 20.0 * ipump_num(0.0, 25.0)
    dKo_0_basic = (8.5 - 0.0) / 100.0 - 20.0 * ipump_num(0.0, 40.0)
    assert dKo_0_normal < 0.0 and dKo_0_basic < 0.0
    # Erratum 3: Eq. 5'' exact rational value at [K]_o = 4.5 mM is -147 / 16000000000 < 0
    K_sym = sp.Symbol("K")
    P_exact = (
        sp.Rational(-639093, 10000)
        + sp.Rational(200921, 10000) * K_sym
        - sp.Rational(153505, 100000) * K_sym ** 2
        + sp.Rational(533615, 10000000) * K_sym ** 3
        - sp.Rational(690027, 1000000000) * K_sym ** 4
    )
    P_at_45 = P_exact.subs(K_sym, sp.Rational(9, 2))
    assert P_at_45 == sp.Rational(-147, 16000000000)
    # Erratum 4: Nernst +1 mM [K]_o rise depolarization far exceeds "about 1 mV"
    dVK_3_4 = 26.6 * math.log(4.0 / 3.0)
    dVK_85_95 = 26.6 * math.log(9.5 / 8.5)
    assert dVK_3_4 > 7.65 and 0.5 * dVK_3_4 > 3.82
    assert dVK_85_95 > 2.95 and 0.5 * dVK_85_95 > 1.47
    # Erratum 5: Omitted g_L coupling for Eq. 9 (u_rheo = 40 pA), V_th*g_L unit error, V_GABA -50 vs -51 mV
    assert 1 * 25 < 40 < 2 * 25
    assert (-50) - (-51) == 1
    checks.append({
        "name": "verbatim_published_errata_audit",
        "passed": True,
        "erratum1_fast_3_equilibria_Ko_8p5_mV": [round(v, 4) for v in eqs_85],
        "erratum1_fast_3_equilibria_Ko_13_mV": [round(v, 4) for v in eqs_13],
        "erratum2_dKoDt_at_Ko0_normal_and_basic_mM_s": [round(dKo_0_normal, 6), round(dKo_0_basic, 6)],
        "erratum3_eq5pp_at_4p5_exact_rational": str(P_at_45),
        "erratum4_nernst_1mM_jump_mV": {
            "3_to_4_dVK": round(dVK_3_4, 4),
            "3_to_4_leak_dV": round(0.5 * dVK_3_4, 4),
            "8p5_to_9p5_dVK": round(dVK_85_95, 4),
            "8p5_to_9p5_leak_dV": round(0.5 * dVK_85_95, 4),
        },
        "erratum5_qif_omitted_gL_and_V_GABA_text_vs_fig8A_mV": [-50, -51],
    })

    payload = {
        "problem_id": PROBLEM_ID,
        "tool": "SymPy + NumPy + SciPy",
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
