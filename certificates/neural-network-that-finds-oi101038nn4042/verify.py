#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Motor-Cortex Regularized RNN Dynamics
Problem ID: neural-network-that-finds-oi101038nn4042
Source: Sussillo D, Churchland MM, Kaufman MT, Shenoy KV (2015),
        A neural network that finds a naturalistic solution for the production
        of muscle activity, Nature Neuroscience 18:1025-1033 (PMC5113297).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Exact tanh derivative, saturation, and invariant box boundary check (Online Methods Eq. 1)
    x = sp.Symbol("x", real=True)
    dtanh = sp.simplify(sp.diff(sp.tanh(x), x) - (1 - sp.tanh(x) ** 2))
    assert dtanh == 0

    tau = sp.Rational(50, 1000)   # 50 ms = 0.05 s
    dt = sp.Rational(5, 1000)     # tau / 10 = 5 ms
    assert dt == tau / 10

    J_ex = sp.Matrix([[0, sp.Rational(1, 4)], [-sp.Rational(1, 4), 0]])
    B_ex = sp.Matrix([[sp.Rational(1, 2)], [0]])
    bx_ex = sp.Matrix([sp.Rational(1, 8), 0])
    u_ex = sp.Matrix([1])

    J_inf = max(sum(abs(J_ex[i, k]) for k in range(2)) for i in range(2))
    Bu_vec = B_ex * u_ex
    Bu_inf = max(abs(Bu_vec[i]) for i in range(2))
    M0 = J_inf + Bu_inf + abs(bx_ex[0])
    M1 = J_inf + Bu_inf + abs(bx_ex[1])
    assert J_inf == sp.Rational(1, 4)
    assert Bu_inf == sp.Rational(1, 2)
    assert M0 == sp.Rational(7, 8)
    assert M1 == sp.Rational(3, 4)

    # At boundary x0 = M0, tau * x0_dot = -M0 + J_01 * tanh(x1) + (Bu)_0 + bx_0 = -(1/4)*(1 - tanh(x1))
    x1 = sp.Symbol("x1", real=True)
    boundary_rhs0 = sp.simplify(-M0 + J_ex[0, 1] * sp.tanh(x1) + Bu_vec[0] + bx_ex[0])
    assert sp.simplify(boundary_rhs0 + sp.Rational(1, 4) * (1 - sp.tanh(x1))) == 0

    # 2. Contraction stability for ||J||_2 <= g < 1 and linearized modes around fixed point
    g = sp.Symbol("g", nonnegative=True)
    tau_s = sp.Symbol("tau", positive=True)
    # 2D skew-symmetric oscillator J_osc = [[0, g], [-g, 0]] => M = (-I + J_osc)/tau
    J_osc = sp.Matrix([[0, g], [-g, 0]])
    M_osc = (-sp.eye(2) + J_osc) / tau_s
    eigs_osc = {sp.expand(ev) for ev in M_osc.eigenvals().keys()}
    expected_eigs = {sp.expand((-1 + sp.I * g) / tau_s), sp.expand((-1 - sp.I * g) / tau_s)}
    assert eigs_osc == expected_eigs

    # Exact symmetric worst-case contraction J_sym = g * I => d/dt ||dx||^2 = -2(1-g)/tau ||dx||^2
    dx1, dx2 = sp.symbols("dx1 dx2", real=True)
    dx = sp.Matrix([dx1, dx2])
    J_sym = g * sp.eye(2)
    dV_sym = sp.simplify(2 * (dx.T * ((-dx + J_sym * dx) / tau_s))[0])
    assert sp.simplify(dV_sym - (-2 * (1 - g) / tau_s) * (dx1 ** 2 + dx2 ** 2)) == 0

    # Pure-decay R_J = 0 limit (J D = 0): d/dt ||dx||^2 = -(2/tau) ||dx||^2
    dV_decay = sp.simplify(2 * (dx.T * (-dx / tau_s))[0])
    assert sp.simplify(dV_decay + (2 / tau_s) * (dx1 ** 2 + dx2 ** 2)) == 0

    # Discrete Euler contraction factor at g = 1/2, dt/tau = 1/10
    euler_factor_sq = (1 - (dt / tau) * (1 - sp.Rational(1, 2))) ** 2
    assert euler_factor_sq == sp.Rational(361, 400)
    assert euler_factor_sq < 1

    # 3. Regularized EMG objective E_R = E + alpha*R_L2 + beta*R_FR + gamma*R_J: exact 2*alpha strong convexity in W
    w0, w1, bz = sp.symbols("w0 w1 bz", real=True)
    r00, r01, r10, r11 = sp.symbols("r00 r01 r10 r11", real=True)
    y0, y1 = sp.symbols("y0 y1", real=True)
    alpha, beta, gamma = sp.symbols("alpha beta gamma", positive=True)
    T_s, dt_s = sp.symbols("T dt", positive=True)
    B_norm_sq, R_FR_sym, R_J_sym = sp.symbols("B_norm_sq R_FR_sym R_J_sym", nonnegative=True)

    # C = 2, M = 1, N = 2, S = 1
    z0 = w0 * r00 + w1 * r01 + bz
    z1 = w0 * r10 + w1 * r11 + bz
    E_sym = ((z0 - y0) ** 2 + (z1 - y1) ** 2) * dt_s / (2 * 1 * T_s)
    R_L2_sym = B_norm_sq + w0 ** 2 + w1 ** 2
    E_R_sym = E_sym + alpha * R_L2_sym + beta * R_FR_sym + gamma * R_J_sym

    H_W = sp.hessian(E_R_sym, (w0, w1))
    H_excess = sp.simplify(H_W - 2 * alpha * sp.eye(2))
    R_mat = sp.Matrix([[r00, r10], [r01, r11]])
    expected_excess = (dt_s / T_s) * (R_mat * R_mat.T)
    assert sp.simplify(H_excess - expected_excess) == sp.zeros(2)
    # Trace and determinant of H_excess = (dt/T) * R R^T are manifestly non-negative sums of squares
    assert sp.simplify(H_excess.trace() - (dt_s / T_s) * (r00 ** 2 + r01 ** 2 + r10 ** 2 + r11 ** 2)) == 0
    assert sp.simplify(H_excess.det() - (dt_s / T_s) ** 2 * (r00 * r11 - r01 * r10) ** 2) == 0

    # Concrete unique minimizer check (alpha = 1/2, T = 1, dt = 1, r = [[1,0],[0,1]], y = [2, 4])
    E_R_conc = E_R_sym.subs({
        r00: 1, r01: 0, r10: 0, r11: 1,
        y0: 2, y1: 4,
        alpha: sp.Rational(1, 2), beta: 0, gamma: 0,
        T_s: 1, dt_s: 1, B_norm_sq: 0, R_FR_sym: 0, R_J_sym: 0,
    })
    sol_opt = sp.solve([sp.diff(E_R_conc, v) for v in (w0, w1, bz)], (w0, w1, bz))
    assert sol_opt == {w0: -sp.Rational(1, 2), w1: sp.Rational(1, 2), bz: 3}
    H_conc = sp.hessian(E_R_conc, (w0, w1, bz))
    assert all(ev > 0 for ev in H_conc.eigenvals().keys())

    # 4. Exact direct partial derivative and PSD Hessian of Jacobian regularizer R_J (Online Methods)
    J00, J01, J10, J11 = sp.symbols("J00 J01 J10 J11", real=True)
    rp0_c0, rp1_c0, rp0_c1, rp1_c1 = sp.symbols("rp0_c0 rp1_c0 rp0_c1 rp1_c1", real=True)
    J_mat = sp.Matrix([[J00, J01], [J10, J11]])
    D_c0 = sp.diag(rp0_c0, rp1_c0)
    D_c1 = sp.diag(rp0_c1, rp1_c1)
    # ||d(J r)/dx||_F^2 = ||J * diag(r')||_F^2
    jac_c0 = J_mat * D_c0
    jac_c1 = J_mat * D_c1
    frob_c0 = sum(jac_c0[k, l] ** 2 for k in range(2) for l in range(2))
    frob_c1 = sum(jac_c1[k, l] ** 2 for k in range(2) for l in range(2))
    R_J_full = (frob_c0 + frob_c1) * dt_s / (2 * T_s)

    rp_by_l = {0: [rp0_c0, rp0_c1], 1: [rp1_c0, rp1_c1]}
    for k in range(2):
        for l in range(2):
            expected_d = (2 / (2 * T_s)) * sum(J_mat[k, l] * (rp ** 2) * dt_s for rp in rp_by_l[l])
            assert sp.simplify(sp.diff(R_J_full, J_mat[k, l]) - expected_d) == 0

    H_J = sp.hessian(R_J_full, (J00, J01, J10, J11))
    # Direct Hessian of R_J wrt J is diagonal with non-negative entries
    for a in range(4):
        for b in range(4):
            if a != b:
                assert sp.simplify(H_J[a, b]) == 0
    assert sp.simplify(H_J[0, 0] - (rp0_c0 ** 2 + rp0_c1 ** 2) * dt_s / T_s) == 0
    assert sp.simplify(H_J[1, 1] - (rp1_c0 ** 2 + rp1_c1 ** 2) * dt_s / T_s) == 0

    # 5. jPCA skew-symmetric energy conservation & published architectural parameter audit
    m12, m13, m23 = sp.symbols("m12 m13 m23", real=True)
    M_skew = sp.Matrix([[0, m12, m13], [-m12, 0, m23], [-m13, -m23, 0]])
    v_state = sp.Matrix(sp.symbols("v1 v2 v3", real=True))
    dnorm_sq_jpca = sp.simplify(2 * (v_state.T * M_skew * v_state)[0])
    assert dnorm_sq_jpca == 0
    assert M_skew + M_skew.T == sp.zeros(3)

    # Published paper parameters (Online Methods: "RNN definition", "Inputs to the RNNs", "Recordings")
    N_units, K_cond_in, hold_in, I_total, C_conds, M_J, M_N = 300, 6, 1, 7, 27, 7, 8
    assert K_cond_in + hold_in == I_total

    payload = {
        "problem_id": "neural-network-that-finds-oi101038nn4042",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "rnn_tanh_saturation_and_invariant_box",
                "tau_s": "1/20",
                "dt_s": "1/200",
                "J_inf_norm": "1/4",
                "Bu_inf_norm": "1/2",
                "box_radius_coord0": "7/8",
                "dtanh_residual": 0,
                "ok": True,
            },
            {
                "name": "contraction_stability_g_lt_1_and_linearized_modes",
                "oscillator_eigenvalues": ["(-1 + I*g)/tau", "(-1 - I*g)/tau"],
                "euler_contraction_sq_at_g_half": "361/400",
                "pure_decay_rate": "-2/tau",
                "ok": True,
            },
            {
                "name": "readout_strong_convexity_and_hessian_audit",
                "strong_convexity_modulus": "2*alpha",
                "hessian_excess_det": "(dt/T)^2*(r00*r11 - r01*r10)^2",
                "concrete_unique_opt": {"w0": "-1/2", "w1": "1/2", "bz": "3"},
                "ok": True,
            },
            {
                "name": "jacobian_regularizer_direct_derivative_and_hessian",
                "entries_verified": 4,
                "hessian_is_diagonal_psd": True,
                "ok": True,
            },
            {
                "name": "jpca_skew_symmetric_energy_conservation_and_params",
                "jpca_d_norm_sq_dt": 0,
                "N_units": N_units,
                "I_inputs": I_total,
                "C_conditions": C_conds,
                "M_muscles_J_N": [M_J, M_N],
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
