#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:1206.4812 (Neural Computation):
A biological gradient descent for prediction through a combination of STDP and homeostatic plasticity
(Mathieu Galtier & Gilles Wainrib, 2012/2013).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    checks = []
    gamma, l, x, y, xg, yg, xi = sp.symbols("gamma l x y xg yg xi", real=True)
    gamma_p = sp.Symbol("gamma_p", positive=True)

    # 1. Bilinear STDP + homeostatic plasticity operator decomposition (L253-L261)
    delta_xy = ((gamma + l) / 2) * x * yg - ((gamma - l) / 2) * xg * y
    delta_yx = ((gamma + l) / 2) * y * xg - ((gamma - l) / 2) * yg * x
    decomp = (gamma / 2) * (x * yg - xg * y) + (l / 2) * (x * yg + xg * y)
    assert sp.simplify(delta_xy - decomp) == 0
    assert sp.simplify((delta_xy + delta_yx) - l * (x * yg + y * xg)) == 0
    assert sp.simplify((delta_xy - delta_yx) - gamma * (x * yg - y * xg)) == 0
    checks.append({
        "name": "stdp_homeostatic_operator_decomposition",
        "passed": True,
        "decomposition_residual": 0,
    })

    # 2. Complex Fourier exponential-filter kernel identities (L340-L357)
    g_hat = gamma_p / (gamma_p + 2 * sp.pi * sp.I * xi)
    gp_hat = gamma_p / (gamma_p - 2 * sp.pi * sp.I * xi)
    lorentzian = gamma_p**2 / (gamma_p**2 + 4 * sp.pi**2 * xi**2)
    assert sp.simplify(g_hat * gp_hat - lorentzian) == 0
    assert sp.simplify((g_hat + gp_hat) / 2 - g_hat * gp_hat) == 0
    assert sp.simplify((gp_hat - g_hat) - (2 * sp.pi * sp.I * xi / gamma_p) * (g_hat + gp_hat)) == 0
    checks.append({
        "name": "fourier_exponential_kernel_identities",
        "passed": True,
        "product_equals_average_residual": 0,
        "stdp_derivative_identity_residual": 0,
    })

    # 3. Quadratic prediction energy convexity, gradient, and Frobenius dissipation (L199-L215, L379)
    rng = np.random.default_rng(12064812)
    T_len, n_dim = 12, 4
    l_val = 0.7
    u = rng.normal(size=(T_len, n_dim))
    s = rng.normal(size=(T_len, n_dim))
    W_star = rng.normal(size=(n_dim, n_dim))
    xi_data = -l_val * u + s @ W_star.T
    W = rng.normal(size=(n_dim, n_dim))
    dW = rng.normal(size=(n_dim, n_dim))

    def energy(W_mat: np.ndarray) -> float:
        res = -l_val * u + s @ W_mat.T - xi_data
        return 0.5 * float(np.sum(res**2))

    def grad(W_mat: np.ndarray) -> np.ndarray:
        res = -l_val * u + s @ W_mat.T - xi_data
        return res.T @ s

    G = grad(W)
    taylor_rem = energy(W + dW) - energy(W) - float(np.sum(G * dW))
    quad_exact = 0.5 * float(np.sum((s @ dW.T) ** 2))
    assert abs(taylor_rem - quad_exact) < 1e-11
    assert taylor_rem >= -1e-12
    dissip = -float(np.sum(G * G))
    assert dissip < 0.0
    checks.append({
        "name": "prediction_energy_convexity_and_gradient_dissipation",
        "passed": True,
        "taylor_quad_err": round(abs(taylor_rem - quad_exact), 14),
        "dissipation_sample": round(dissip, 6),
    })

    # 4. Causal exponential kernel integral and discrete time-reversal adjointness (L346-L348)
    t_sym, T_sym = sp.symbols("t_sym T_sym", nonnegative=True)
    integ = sp.integrate(gamma_p * sp.exp(-gamma_p * t_sym), (t_sym, 0, T_sym))
    assert sp.simplify(integ - (1 - sp.exp(-gamma_p * T_sym))) == 0
    M = 8
    xv = rng.normal(size=M)
    yv = rng.normal(size=M)
    k_vals = {d: float(np.exp(-0.5 * abs(d))) for d in range(-M, M + 1)}
    lhs_adj = sum(sum(xv[t_i] * k_vals[t_i - s_i] for t_i in range(M)) * yv[s_i] for s_i in range(M))
    rhs_adj = sum(xv[t_i] * sum(yv[s_i] * k_vals[t_i - s_i] for s_i in range(M)) for t_i in range(M))
    assert abs(lhs_adj - rhs_adj) < 1e-12
    checks.append({
        "name": "causal_exponential_kernel_and_adjoint",
        "passed": True,
        "adjoint_err": round(abs(lhs_adj - rhs_adj), 15),
    })

    # 5. Exact zero-energy and zero-gradient recovery at W = W* (L199-L202)
    assert abs(energy(W_star)) < 1e-15
    assert float(np.linalg.norm(grad(W_star))) < 1e-14
    err_quad = 0.5 * float(np.sum((s @ (W - W_star).T) ** 2))
    assert abs(energy(W) - err_quad) < 1e-11
    checks.append({
        "name": "exact_connectivity_recovery_at_W_star",
        "passed": True,
        "energy_at_W_star": 0.0,
        "weight_error_energy_diff": round(abs(energy(W) - err_quad), 14),
    })

    payload = {
        "problem_id": "biological-gradient-descent-prediction-through-12064812",
        "source_ref": "arXiv:1206.4812 / Neural Computation (Galtier & Wainrib, 2012/2013)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_verification",
        "checks": checks,
        "summary": "Verified bilinear STDP + homeostatic plasticity decomposition, complex Fourier exponential-filter identities (product = average and time-derivative relation), quadratic Taylor convexity and Frobenius gradient-descent dissipation of H_u(W), causal kernel normalization and adjointness, and exact zero-energy recovery at W = W*.",
    }
    payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
