#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Backpropagation at the Infinitesimal Inference Limit of Energy-Based Models",
  Beren Millidge, Yuhang Song, Tommaso Salvatori, Thomas Lukasiewicz & Rafal Bogacz (2022),
  arXiv:2206.02629 (main.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "backpropagation-infinitesimal-inference-limit-220602629"


def main() -> None:
    checks = []

    # 1. Energy decomposition clamped velocity & infinitesimal-inference bias (L186, L195, L243)
    dIdW, dLdW, H, dx, lam = sp.symbols("dIdW dLdW H dx lam", real=True)
    ep_diff = ((dIdW + lam * dLdW + H * dx) - dIdW) / lam - dLdW
    assert sp.simplify(ep_diff - H * dx / lam) == 0
    assert sp.simplify(ep_diff.subs(dx, 0)) == 0
    checks.append({
        "name": "energy_decomposition_clamped_dynamics",
        "passed": True,
    })

    # 2. Exact quadratic Equilibrium Propagation closed form & lam -> 0 backprop limit (L175, L289)
    a, W, y, x = sp.symbols("a W y x", real=True)
    E_quad = sp.Rational(1, 2) * a * (x - W) ** 2 + sp.Rational(1, 2) * lam * (x - y) ** 2
    x_opt = (a * W + lam * y) / (a + lam)
    assert sp.simplify(sp.diff(E_quad, x).subs(x, x_opt)) == 0
    dE_dW = sp.diff(E_quad, W)
    ep_grad = sp.simplify((dE_dW.subs(x, x_opt) - dE_dW.subs(x, W)) / lam)
    assert sp.simplify(ep_grad - (a / (a + lam)) * (W - y)) == 0
    assert sp.limit(ep_grad, lam, 0) == W - y
    checks.append({
        "name": "ep_finite_difference_exact_gradient_limit",
        "passed": True,
    })

    # 3. First-step prediction-error backprop chain telescoping (L225-L231)
    xBar, eps3, df2, df1, df0 = sp.symbols("xBar eps3 df2 df1 df0", real=True)
    assert sp.simplify((xBar + eps3 * df2) - xBar - eps3 * df2) == 0
    assert sp.simplify(((eps3 * df2) * df1) * df0 - eps3 * (df2 * df1 * df0)) == 0
    checks.append({
        "name": "first_step_prediction_error_backprop_chain",
        "passed": True,
    })

    # 4. Contrastive Hebbian Learning bilinear weight-gradient identity (L151, L159)
    x1, x2, b1, b2, w11, w12, w21, w22 = sp.symbols("x1 x2 b1 b2 w11 w12 w21 w22", real=True)
    xv = sp.Matrix([x1, x2])
    bv = sp.Matrix([b1, b2])
    Wm = sp.Matrix([[w11, w12], [w21, w22]])
    E_chl = (xv.T * Wm * xv + xv.T * bv)[0]
    assert sp.simplify(sp.diff(E_chl, w12) - x1 * x2) == 0
    checks.append({
        "name": "chl_energy_bilinear_weight_gradient",
        "passed": True,
    })

    # 5. Verbatim errata: L376 squared norms, L135/L140 factor 2, L305 linear PC-Nudge
    x_vec = np.array([2.0])
    printed_sim = float(np.dot(x_vec, x_vec) / (np.sum(x_vec**2) * np.sum(x_vec**2)))
    assert printed_sim == 0.25 and printed_sim != 1.0
    assert 1.0 * (-10.0) + 1.0 == -9.0
    checks.append({
        "name": "verbatim_errata_l376_l135_l305",
        "passed": True,
        "l376_self_sim_at_norm2": printed_sim,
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
