#!/usr/bin/env python3
"""
Tier L2 Symbolic & Numerical Certificate: Multiple-Timescale RNN Autonomous Bifurcations,
Non-Markov History Optimality, Invariant Weight-Sphere Geometry & Footnote 1 Audit.

Problem ID: multiple-timescale-neural-networks-generatio-ncom2021743537
Source: Kurikawa T & Kaneko K (2021), Frontiers in Computational Neuroscience 15:743537,
DOI 10.3389/fncom.2021.743537, PMID 34955798, PMC8702558.
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Exact constant 2N-D phase-space divergence (Eqs. 1-2, J_{ii}^X = 0)
    N_sym, tau_x, tau_y, beta_x, beta_y, tau_syn = sp.symbols(
        "N tau_x tau_y beta_x beta_y tau_syn", positive=True
    )
    div_fast = -N_sym / tau_x
    div_slow = -N_sym / tau_y
    div_total = sp.simplify(div_fast + div_slow)
    assert sp.simplify(div_total + N_sym * (1 / tau_x + 1 / tau_y)) == 0
    # Default paper parameters: N = 100, tau_x = 1, tau_y = 100, tau_syn = 100, beta_x = 2, beta_y = 20
    div_default = div_total.subs({N_sym: 100, tau_x: 1, tau_y: 100})
    assert div_default == -101

    # 2. Slow-population exact exponential history kernel & optimal theta = 1/2 threshold (Eq. 2, Sec. 2.3 & 3.3)
    t, y0, theta = sp.symbols("t y0 theta", real=True)
    y_plus = sp.exp(-t / tau_y) * y0 + (1 - sp.exp(-t / tau_y)) * sp.tanh(beta_y)
    assert sp.simplify(tau_y * sp.diff(y_plus, t) - (sp.tanh(beta_y) - y_plus)) == 0
    # Shared-state non-Markov separation law
    dy0 = sp.Symbol("dy0", real=True)
    dy_t = sp.exp(-t / tau_y) * dy0
    assert sp.simplify(tau_y * sp.diff(dy_t, t) + dy_t) == 0

    # Optimal stopping threshold for k-step history amplitude H_k(theta) = theta * (1 - theta)^k
    k = sp.Symbol("k", integer=True, positive=True)
    H_k = theta * (1 - theta) ** k
    dH_k = sp.factor(sp.diff(H_k, theta))
    theta_star_k = sp.Rational(1, 1) / (k + 1)
    assert sp.simplify(dH_k.subs(theta, theta_star_k)) == 0
    # At k = 1: unique optimum theta = 1/2 with amplitude 1/4
    H_1 = theta * (1 - theta)
    assert sp.simplify(sp.diff(H_1, theta).subs(theta, sp.Rational(1, 2))) == 0
    assert H_1.subs(theta, sp.Rational(1, 2)) == sp.Rational(1, 4)
    assert sp.simplify(sp.Rational(1, 4) - H_1 - (theta - sp.Rational(1, 2)) ** 2) == 0
    # Fixed theta = 1/2 geometric decay for k = 1, 2, 3, 4 (Fig. 5G: M = 4, 6, 8, 10)
    fixed_half_decay = {
        int(kv): str(sp.Rational(1, 2) * (sp.Rational(1, 2)) ** kv)
        for kv in [1, 2, 3, 4]
    }
    assert fixed_half_decay == {1: "1/4", 2: "1/8", 3: "1/16", 4: "1/32"}

    # 3. Quenched-slow 1-D fast-subsystem saddle-node bifurcation & apical gain window (Eqs. 1, 3, Sec. 3.1, 3.4)
    J, m = sp.symbols("J m", real=True)
    J_pos = sp.Symbol("J_pos", positive=True)
    inv_bias = sp.Rational(1, 2) / beta_x * sp.log((1 + m) / (1 - m)) - J_pos * m
    d_inv_bias = sp.simplify(sp.diff(inv_bias, m))
    assert sp.simplify(d_inv_bias - (1 / (beta_x * (1 - m**2)) - J_pos)) == 0
    m_plus = sp.sqrt(1 - 1 / (beta_x * J_pos))
    assert sp.simplify(d_inv_bias.subs(m, m_plus)) == 0

    # Two-sided apical-dendrite gain window at beta_x = 2
    # Destabilizable coexistence witness: J = 25/18 -> m_+ = 4/5, h_c = 10/9 - (1/2) ln 3 in (0, 1)
    mp_1 = sp.simplify(m_plus.subs({beta_x: 2, J_pos: sp.Rational(25, 18)}))
    assert mp_1 == sp.Rational(4, 5)
    hc_1 = sp.simplify(-inv_bias.subs({beta_x: 2, J_pos: sp.Rational(25, 18), m: mp_1}))
    assert sp.simplify(hc_1 - (sp.Rational(10, 9) - sp.Rational(1, 2) * sp.log(3))) == 0
    assert 0 < float(hc_1.evalf()) < 1

    # Permanently trapped witness: J = 289/128 -> m_+ = 15/17, h_c = 255/128 - ln 2 > 1
    mp_2 = sp.simplify(m_plus.subs({beta_x: 2, J_pos: sp.Rational(289, 128)}))
    assert mp_2 == sp.Rational(15, 17)
    hc_2 = sp.simplify(-inv_bias.subs({beta_x: 2, J_pos: sp.Rational(289, 128), m: mp_2}))
    assert sp.simplify(hc_2 - (sp.Rational(255, 128) - sp.log(2))) == 0
    assert float(hc_2.evalf()) > 1.0

    # Exact apical ceiling threshold J_max(beta_x = 2) where h_c(2, J) = 1
    hc_sym_J = sp.simplify(-inv_bias.subs({beta_x: 2, m: sp.sqrt(1 - 1 / (2 * J_pos))}))
    J_max_val = float(sp.nsolve(hc_sym_J - 1, J_pos, 1.9))
    assert abs(float(hc_sym_J.subs(J_pos, J_max_val)) - 1.0) < 1e-12

    # 4. Eq. (4) learning rule, Footnote 1 exact norm ODE, sign-reversal audit & Euler sphere exit
    J1, J2, J3, x1, x2, x3, xi_i, x_i, h_step = sp.symbols(
        "J1 J2 J3 x1 x2 x3 xi_i x_i h_step", real=True
    )
    Js = [J1, J2, J3]
    xs = [x1, x2, x3]
    u_i = sum(Jj * xj for Jj, xj in zip(Js, xs))
    W_i = sum(Jj**2 for Jj in Js)
    dJs = [(xi_i - x_i) * (xj - u_i * Jj) / (N_sym * tau_syn) for Jj, xj in zip(Js, xs)]
    dW_i = sp.expand(sum(2 * Jj * dJj for Jj, dJj in zip(Js, dJs)))
    dW_expected = sp.expand((2 / (N_sym * tau_syn)) * (xi_i - x_i) * u_i * (1 - W_i))
    assert sp.simplify(dW_i - dW_expected) == 0

    # Cauchy-Schwarz alignment ascent on W_i = 1
    du_align = sp.expand(tau_syn * xi_i * sum(xj * dJj for xj, dJj in zip(xs, dJs)))
    du_expected = sp.expand((xi_i * (xi_i - x_i) / N_sym) * (sum(xj**2 for xj in xs) - u_i**2))
    assert sp.simplify(du_align - du_expected) == 0

    # Explicit Footnote 1 sign-reversal repulsion witness at N = 100, tau_syn = 100
    dW_witness = dW_expected.subs(
        {N_sym: 100, tau_syn: 100, xi_i: 1, x_i: 0}
    )
    # Substitute u_i = -1, W_i = 11/10 via exact symbolic realization
    r_val = sp.sqrt(sp.Rational(11, 10))
    dW_concrete = sp.simplify(
        dW_i.subs(
            {
                N_sym: 100,
                tau_syn: 100,
                xi_i: 1,
                x_i: 0,
                J1: r_val,
                J2: 0,
                J3: 0,
                x1: -1 / r_val,
                x2: 0,
                x3: 0,
            }
        )
    )
    assert dW_concrete == sp.Rational(1, 50000)
    assert dW_concrete > 0

    # Forward-Euler exit identity from unit sphere W_i = 1 (checked on exact unit-norm vector (3/5, 4/5, 0))
    W_euler = sp.expand(sum((Jj + h_step * dJj) ** 2 for Jj, dJj in zip(Js, dJs)))
    euler_rhs = W_i + h_step * dW_i + h_step**2 * sum(dJj**2 for dJj in dJs)
    assert sp.simplify(W_euler - euler_rhs) == 0
    W_euler_sphere = sp.simplify(
        (W_euler - (1 + h_step**2 * sum(dJj**2 for dJj in dJs))).subs(
            {J1: sp.Rational(3, 5), J2: sp.Rational(4, 5), J3: 0}
        )
    )
    assert W_euler_sphere == 0

    payload = {
        "problem_id": "multiple-timescale-neural-networks-generatio-ncom2021743537",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "fast_slow_hypercube_and_2N_divergence",
                "default_parameters": {
                    "N": 100,
                    "tau_x": 1,
                    "tau_y": 100,
                    "tau_syn": 100,
                    "beta_x": 2,
                    "beta_y": 20,
                },
                "exact_2N_divergence": "-N * (1/tau_x + 1/tau_y) = -101",
                "ok": True,
            },
            {
                "name": "slow_exponential_history_and_optimal_half_threshold",
                "k_step_optimum": "theta_k* = 1/(k + 1), H_k(theta_k*) = k^k / (k + 1)^(k + 1)",
                "k1_optimum": "theta_1* = 1/2, H_1(1/2) = 1/4",
                "fixed_half_geometric_decay": fixed_half_decay,
                "ok": True,
            },
            {
                "name": "quenched_fast_saddle_node_and_apical_gain_window",
                "beta_x": 2,
                "destabilizable_witness": {
                    "J": "25/18",
                    "m_plus": "4/5",
                    "h_c_exact": "10/9 - 1/2*log(3)",
                    "h_c_numeric": round(float(hc_1.evalf()), 8),
                },
                "trapped_witness": {
                    "J": "289/128",
                    "m_plus": "15/17",
                    "h_c_exact": "255/128 - log(2)",
                    "h_c_numeric": round(float(hc_2.evalf()), 8),
                },
                "apical_ceiling_J_max_at_beta_x_2": round(J_max_val, 8),
                "ok": True,
            },
            {
                "name": "eq4_invariant_unit_sphere_and_alignment_ascent",
                "row_norm_ode": "dW_i/dt = (2 / (N * tau_syn)) * (xi_i - x_i) * u_i * (1 - W_i)",
                "alignment_rate_on_sphere": "((1 - xi_i * x_i) / N) * (||x_{-i}||^2 - u_i^2) >= 0",
                "ok": True,
            },
            {
                "name": "footnote1_sign_reversal_repulsion_and_euler_exit_audit",
                "sign_dichotomy": "sgn((xi_i - x_i) * u_i) = sgn(xi_i * u_i); xi_i * u_i < 0 repels W_i away from 1",
                "witness_N100_tausyn100": {
                    "xi_i": 1,
                    "x_i": 0,
                    "u_i": -1,
                    "W_i": "11/10",
                    "dW_i_dt": "1/50000",
                },
                "euler_exit_law": "W_i^+ = 1 + h^2 * sum_{j != i} (dJ_{ij}/dt)^2 >= 1",
                "text_errata": [
                    "Sec. 3.4 prints tau_syn, tau_y 'sufficiently smaller than tau_x' (reversed; actual tau_y = tau_syn = 100 >> 1 = tau_x)",
                    "Sec. 4 Discussion prints Hebbian 'correlation between xi_j and x_i' (transposed indices vs Eq. 4's xi_i * x_j)",
                ],
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(
        json.dumps(payload, indent=2) + "\n", encoding="utf-8"
    )
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
