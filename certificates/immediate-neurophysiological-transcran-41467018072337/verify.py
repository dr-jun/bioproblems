#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Transcranial Electrical Stimulation (TES) Electric Field Biophysics
Problem ID: immediate-neurophysiological-transcran-41467018072337
Source: Liu A, Vöröslakos M, Kronberg G, Henin S, Krause MR, Huang Y, Opitz A,
        Mehta A, Pack CC, Krekelberg B, Berényi A, Parra LC, Melloni L,
        Devinsky O, Buzsáki G (2018), Nature Communications 9:5092 (PMC6269428).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Quasistatic Ohm's law J = sigma E, Joule power density p = J . E = sigma ||E||^2 = ||J||^2 / sigma,
    #    quadratic scaling, and ohmic scalp-skull shunting (rho_scalp = 2 Ohm*m, rho_skull = 160 Ohm*m).
    sigma, c = sp.symbols("sigma c", positive=True)
    Ex, Ey, Ez = sp.symbols("Ex Ey Ez", real=True)
    E_vec = sp.Matrix([Ex, Ey, Ez])
    J_vec = sigma * E_vec
    norm_E_sq = E_vec.dot(E_vec)
    norm_J_sq = J_vec.dot(J_vec)
    p_joule = J_vec.dot(E_vec)

    assert sp.simplify(p_joule - sigma * norm_E_sq) == 0
    assert sp.simplify(p_joule - norm_J_sq / sigma) == 0
    p_scaled = (sigma * (c * E_vec)).dot(c * E_vec)
    assert sp.simplify(p_scaled - c**2 * p_joule) == 0

    rho_scalp = sp.Rational(2)      # ~2 Ohm*m (Liu et al. 2018, In vivo human studies, ref 80)
    rho_skull = sp.Rational(160)    # ~160 Ohm*m (Liu et al. 2018, In vivo human studies, ref 80)
    sigma_scalp = 1 / rho_scalp
    sigma_skull = 1 / rho_skull
    shunt_frac = sp.simplify(sigma_scalp / (sigma_scalp + sigma_skull))
    assert shunt_frac == sp.Rational(80, 81)
    assert shunt_frac > sp.Rational(3, 4)  # >75% shunting across low-resistance scalp

    # 2. Directional passive-cable polarization Delta V_m = lam * E * cos(theta)
    #    and 3D Cauchy-Schwarz / Lagrange identity ||E||^2 ||u||^2 - (E.u)^2 = ||E x u||^2 >= 0.
    lam = sp.Symbol("lam", nonnegative=True)
    E_amp, theta = sp.symbols("E theta", real=True)
    dVm = lam * E_amp * sp.cos(theta)
    assert sp.simplify(dVm.subs(theta, 0) - lam * E_amp) == 0
    assert sp.simplify(dVm.subs(theta, sp.pi / 2)) == 0
    assert sp.simplify(dVm.subs(theta, sp.pi) + lam * E_amp) == 0
    assert sp.simplify(dVm.subs(theta, theta + sp.pi) + dVm) == 0
    assert sp.simplify(sp.diff(dVm, theta) + lam * E_amp * sp.sin(theta)) == 0

    ux, uy, uz = sp.symbols("ux uy uz", real=True)
    u_vec = sp.Matrix([ux, uy, uz])
    cross_vec = E_vec.cross(u_vec)
    lagrange_res = sp.simplify(
        E_vec.dot(E_vec) * u_vec.dot(u_vec) - (E_vec.dot(u_vec)) ** 2 - cross_vec.dot(cross_vec)
    )
    assert lagrange_res == 0

    # Empirical in vitro / human pyramidal polarization (1 V/m -> 0.2 mV; 0.5 V/m -> 0.1 mV vs 20 mV threshold)
    lam_pyramidal = sp.Rational(2, 10000)  # 0.2 mm = 0.2 mV / (1 V/m)
    assert lam_pyramidal * 1 == sp.Rational(2, 10000)
    assert lam_pyramidal * sp.Rational(1, 2) == sp.Rational(1, 10000)
    threshold_ratio = sp.Rational(1, 10000) / sp.Rational(20, 1000)
    assert threshold_ratio == sp.Rational(1, 200)

    # 3. Passive RC neuronal membrane ODE tau_m * dV/dt + V = Delta V_0 * exp(i * omega * t)
    #    => transfer function H(i*omega) = 1 / (1 + i*omega*tau_m), amplitude |Delta V_m| = Delta V_0 / sqrt(1 + (omega*tau_m)^2).
    dV0, omega, tau = sp.symbols("dV0 omega tau", positive=True)
    t = sp.Symbol("t", real=True)
    H = 1 / (1 + sp.I * omega * tau)
    V_ss = H * dV0 * sp.exp(sp.I * omega * t)
    ode_res = sp.simplify(tau * sp.diff(V_ss, t) + V_ss - dV0 * sp.exp(sp.I * omega * t))
    assert ode_res == 0

    amp_expr = dV0 / sp.sqrt(1 + (omega * tau) ** 2)
    assert sp.simplify(sp.Abs(H) * dV0 - amp_expr) == 0
    # Exact frequency derivative d/domega [Delta V_0 / sqrt(1 + (omega*tau)^2)]
    d_amp = sp.simplify(sp.diff(amp_expr, omega))
    expected_d_amp = -(dV0 * tau**2 * omega) / (1 + (omega * tau) ** 2) ** sp.Rational(3, 2)
    assert sp.simplify(d_amp - expected_d_amp) == 0
    # Exact -3 dB half-power corner at omega_c = 1 / tau (f_c = 1 / (2*pi*tau))
    amp_corner = sp.simplify(amp_expr.subs(omega, 1 / tau))
    assert sp.simplify(amp_corner - dV0 / sp.sqrt(2)) == 0
    assert sp.simplify(amp_corner**2 - dV0**2 / 2) == 0

    # 4. Concrete cortical (tau_m = 30 ms) and hippocampal (50 Hz, 70% drop) attenuation audit
    tau_cortex = sp.Rational(3, 100)  # 30 ms (Liu et al. 2018, Hypothesized immediate effects & Novel TES methods)
    fc_cortex_hz = 1 / (2 * sp.pi * tau_cortex)  # 50 / (3*pi) ~ 5.305 Hz
    assert sp.simplify(fc_cortex_hz - sp.Rational(50, 3) / sp.pi) == 0
    gain_at_33_3hz = 1 / sp.sqrt(1 + (2 * sp.pi * (1 / tau_cortex) * tau_cortex) ** 2)
    assert sp.simplify(gain_at_33_3hz - 1 / sp.sqrt(1 + 4 * sp.pi**2)) == 0
    gain_at_2khz = 1 / sp.sqrt(1 + (2 * sp.pi * 2000 * tau_cortex) ** 2)
    assert sp.simplify(gain_at_2khz - 1 / sp.sqrt(1 + 14400 * sp.pi**2)) == 0
    assert float(gain_at_2khz.evalf()) < 0.003  # >99.7% carrier attenuation at 2 kHz TI frequency

    # Solve 1 / sqrt(1 + (2*pi*50*tau_hipp)^2) = 0.30 (70% reduction at 50 Hz, Deans et al. 2007 cited in paper)
    tau_hipp_sol = sp.solve(sp.Eq(1 / sp.sqrt(1 + (100 * sp.pi * tau) ** 2), sp.Rational(3, 10)), tau)
    assert len(tau_hipp_sol) == 1
    assert sp.simplify(tau_hipp_sol[0] - sp.sqrt(91) / (300 * sp.pi)) == 0
    tau_hipp_ms = float((tau_hipp_sol[0] * 1000).evalf())
    assert 10.0 < tau_hipp_ms < 10.2  # ~10.12 ms

    # 5. Temporal interference envelope beat identity (2 kHz + 2.01 kHz -> 10 Hz beat, Novel TES methods)
    f1_sym, f2_sym = sp.symbols("f1 f2", real=True)
    ti_sum_sym = sp.cos(2 * sp.pi * f1_sym * t) + sp.cos(2 * sp.pi * f2_sym * t)
    ti_factored_sym = 2 * sp.cos(sp.pi * (f2_sym - f1_sym) * t) * sp.cos(sp.pi * (f1_sym + f2_sym) * t)
    assert sp.simplify((ti_sum_sym - ti_factored_sym).rewrite(sp.exp)) == 0
    f1, f2 = sp.Integer(2000), sp.Integer(2010)
    ti_sum = ti_sum_sym.subs({f1_sym: f1, f2_sym: f2})
    ti_factored = ti_factored_sym.subs({f1_sym: f1, f2_sym: f2})
    assert sp.simplify((ti_sum - ti_factored).rewrite(sp.exp)) == 0
    beat_freq_hz = int(f2 - f1)
    assert beat_freq_hz == 10

    payload = {
        "problem_id": "immediate-neurophysiological-transcran-41467018072337",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "ohmic_joule_and_scalp_shunting",
                "joule_residual": 0,
                "scalp_skull_conductivity_ratio": 80,
                "shunt_fraction_exact": "80/81",
                "exceeds_75pct_shunting": True,
                "ok": True,
            },
            {
                "name": "directional_passive_cable_polarization",
                "lagrange_3d_identity_residual": 0,
                "pyramidal_lambda_mm": 0.2,
                "human_0p5Vm_to_20mV_threshold_ratio": "1/200",
                "ok": True,
            },
            {
                "name": "rc_membrane_low_pass_ode_and_cutoff",
                "ode_residual": 0,
                "derivative_residual": 0,
                "half_power_at_omega_c": "1/2",
                "ok": True,
            },
            {
                "name": "empirical_ac_attenuation_audit",
                "cortical_tau_ms": 30,
                "cortical_fc_hz": round(float(fc_cortex_hz.evalf()), 4),
                "gain_at_33p3hz": round(float(gain_at_33_3hz.evalf()), 4),
                "gain_at_2khz_ti_carrier": round(float(gain_at_2khz.evalf()), 6),
                "hippocampal_50hz_70pct_drop_tau_ms": round(tau_hipp_ms, 3),
                "ok": True,
            },
            {
                "name": "temporal_interference_envelope_beat_identity",
                "carrier_f1_hz": 2000,
                "carrier_f2_hz": 2010,
                "beat_envelope_hz": beat_freq_hz,
                "trig_identity_residual": 0,
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
