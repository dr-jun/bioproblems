#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Zebrafish Closed-Loop Visuomotor Feedback Gain Adaptation
Problem ID: brain-wide-neuronal-dynamics-038nature11057
Source: Ahrens MB, Li JM, Orger MB, Robson DN, Schier AF, Engert F, Portugues R (2012),
        Brain-wide neuronal dynamics during motor adaptation in zebrafish,
        Nature 485(7399):471-477 (PMC3618960, DOI 10.1038/nature11057).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    v0, g, g1, g2, g_low, g_high, k, m, m0, t = sp.symbols(
        "v0 g g1 g2 g_low g_high k m m0 t", positive=True
    )
    lam = sp.Symbol("lam", real=True)

    # 1. Closed-loop optic-flow law, zero-drift recalibration m*(g) = v0 / g, derivative & convexity
    v_stim = v0 - g * m
    v_fish = -v0 + g * m
    assert sp.simplify(v_fish + v_stim) == 0

    sol_m = sp.solve(sp.Eq(v_stim, 0), m)
    assert sol_m == [v0 / g]
    m_star = sol_m[0]

    dm_dg = sp.diff(m_star, g)
    d2m_dg2 = sp.diff(m_star, g, 2)
    assert sp.simplify(dm_dg - (-v0 / g**2)) == 0
    assert sp.simplify(d2m_dg2 - (2 * v0 / g**3)) == 0

    # Exact algebraic convexity gap for m*(g) = v0 / g on (0, inf)
    convex_gap = sp.simplify(
        lam * (v0 / g1) + (1 - lam) * (v0 / g2) - v0 / (lam * g1 + (1 - lam) * g2)
    )
    expected_gap = v0 * lam * (1 - lam) * (g1 - g2) ** 2 / (
        g1 * g2 * (lam * g1 + (1 - lam) * g2)
    )
    assert sp.simplify(convex_gap - expected_gap) == 0

    # 2. Proportional visual-error adaptation ODE dm/dt = k * (v0 - g * m) & exponential convergence
    m_t = v0 / g + (m0 - v0 / g) * sp.exp(-k * g * t)
    v_stim_t = sp.simplify(v0 - g * m_t)

    assert sp.simplify(m_t.subs(t, 0) - m0) == 0
    assert sp.simplify(sp.diff(m_t, t) - k * v_stim_t) == 0
    assert sp.simplify(v_stim_t - (v0 - g * m0) * sp.exp(-k * g * t)) == 0
    assert sp.limit(m_t, t, sp.oo) == v0 / g
    assert sp.limit(v_stim_t, t, sp.oo) == 0

    lyap_lhs = sp.simplify((m_t - v0 / g) ** 2)
    lyap_rhs = (m0 - v0 / g) ** 2 * sp.exp(-2 * k * g * t)
    assert sp.simplify(lyap_lhs - lyap_rhs) == 0

    # 3. Exact gain-switch transient asymmetry ratio g_high / g_low
    m_star_low = v0 / g_low
    m_star_high = v0 / g_high
    v_up = sp.simplify(v0 - g_high * m_star_low)
    v_down = sp.simplify(v0 - g_low * m_star_high)

    assert sp.simplify(v_up - (-v0 * (g_high / g_low - 1))) == 0
    assert sp.simplify(v_down - (v0 * (1 - g_low / g_high))) == 0

    # Since g_high > g_low, |v_up| = -v_up and |v_down| = v_down
    transient_ratio = sp.simplify((-v_up) / v_down)
    motor_ratio = sp.simplify(m_star_low / m_star_high)
    tau_low = 1 / (k * g_low)
    tau_high = 1 / (k * g_high)
    tau_ratio = sp.simplify(tau_low / tau_high)

    assert sp.simplify(transient_ratio - g_high / g_low) == 0
    assert sp.simplify(motor_ratio - g_high / g_low) == 0
    assert sp.simplify(tau_ratio - g_high / g_low) == 0

    # 4. Exact cumulative spatial drift cancellation over a full g_low -> g_high -> g_low cycle
    dx_up = sp.simplify(sp.integrate(v_up * sp.exp(-k * g_high * t), (t, 0, sp.oo)))
    dx_down = sp.simplify(sp.integrate(v_down * sp.exp(-k * g_low * t), (t, 0, sp.oo)))
    expected_dx_down = v0 * (g_high - g_low) / (k * g_low * g_high)
    assert sp.simplify(dx_up + expected_dx_down) == 0
    assert sp.simplify(dx_down - expected_dx_down) == 0
    assert sp.simplify(dx_up + dx_down) == 0

    # 5. Quantitative audit with Ahrens et al. (2012) Methods 1 parameters
    # Baseline grating velocity v0 = 1 cm/s, gain ratio g_high / g_low in [2, 5]
    v0_val = sp.Rational(1)
    # Boundary checks at R = 2 and R = 5
    for r_val, exp_up, exp_down in [
        (sp.Rational(2), sp.Rational(1), sp.Rational(1, 2)),
        (sp.Rational(5), sp.Rational(4), sp.Rational(4, 5)),
    ]:
        up_mag = v0_val * (r_val - 1)
        down_mag = v0_val * (1 - 1 / r_val)
        assert up_mag == exp_up
        assert down_mag == exp_down
        assert up_mag / down_mag == r_val

    # Witness matching Lean theorem nonvacuous: v0 = 1 cm/s, g_low = 1/2, g_high = 2, k = 1/2
    w_subs = {v0: sp.Rational(1), g_low: sp.Rational(1, 2), g_high: sp.Rational(2), k: sp.Rational(1, 2)}
    w_m_low = m_star_low.subs(w_subs)
    w_m_high = m_star_high.subs(w_subs)
    w_v_up = v_up.subs(w_subs)
    w_v_down = v_down.subs(w_subs)
    w_ratio = abs(w_v_up) / abs(w_v_down)
    w_tau_low = tau_low.subs(w_subs)
    w_tau_high = tau_high.subs(w_subs)
    w_cycle_drift = (dx_up + dx_down).subs(w_subs)

    assert w_m_low == sp.Rational(2)
    assert w_m_high == sp.Rational(1, 2)
    assert w_v_up == sp.Rational(-3)
    assert w_v_down == sp.Rational(3, 4)
    assert w_ratio == sp.Rational(4)
    assert w_tau_low == sp.Rational(4)
    assert w_tau_high == sp.Rational(1)
    assert w_cycle_drift == 0

    payload = {
        "problem_id": "brain-wide-neuronal-dynamics-038nature11057",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "zero_drift_recalibration_and_convexity",
                "m_star": "v0/g",
                "dm_star_dg": "-v0/g^2",
                "d2m_star_dg2": "2*v0/g^3",
                "velocity_duality_residual": 0,
                "ok": True,
            },
            {
                "name": "proportional_error_ode_and_convergence",
                "ode_residual": 0,
                "limit_m_t": "v0/g",
                "limit_v_stim_t": 0,
                "lyapunov_decay_rate": "2*k*g",
                "ok": True,
            },
            {
                "name": "gain_switch_transient_asymmetry_ratio",
                "transient_magnitude_ratio": "g_high/g_low",
                "equilibrium_motor_ratio": "g_high/g_low",
                "time_constant_ratio": "g_high/g_low",
                "ok": True,
            },
            {
                "name": "periodic_cycle_drift_conservation",
                "dx_up": "-v0*(g_high - g_low)/(k*g_low*g_high)",
                "dx_down": "v0*(g_high - g_low)/(k*g_low*g_high)",
                "net_cycle_drift": 0,
                "ok": True,
            },
            {
                "name": "methods1_zebrafish_parameter_audit",
                "baseline_v0_cm_s": "1",
                "gain_ratio_range": [2, 5],
                "witness_g_low": "1/2",
                "witness_g_high": "2",
                "witness_v_up_cm_s": "-3",
                "witness_v_down_cm_s": "3/4",
                "witness_ratio": "4",
                "witness_tau_low_s": "4",
                "witness_tau_high_s": "1",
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
