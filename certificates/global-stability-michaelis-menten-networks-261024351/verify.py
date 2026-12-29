#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Global stability of Michaelis-Menten networks",
  Eduardo D. Sontag (2026),
  arXiv:2610.24351 (main.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "global-stability-michaelis-menten-networks-261024351"


def main() -> None:
    checks = []

    # 1. Michaelis-Menten activation & inhibition elasticity / gain lemma (Lemma lem:gain, L162-L165)
    a, k, s = sp.symbols("a k s", positive=True)
    h_act = a * s / (k + s)
    h_inh = a * k / (k + s)
    dh_act = sp.diff(h_act, s)
    dh_inh = sp.diff(h_inh, s)
    assert sp.simplify(s * dh_act / h_act - (1 - h_act / a)) == 0
    assert sp.simplify(h_act - s * dh_act - h_act ** 2 / a) == 0
    assert sp.simplify(s * (-dh_inh) / h_inh - (1 - h_inh / a)) == 0
    assert sp.simplify(h_inh - s * (-dh_inh) - h_inh ** 2 / a) == 0
    checks.append({
        "name": "michaelis_menten_elasticity_and_gain_lemma",
        "passed": True,
    })

    # 2. Strict 1D Thompson-metric contraction (Eq. eq:contract1d, L169)
    rng = np.random.default_rng(2026)
    a_v, k_v = 3.5, 1.8
    s_arr = rng.uniform(0.05, 25.0, size=200)
    t_arr = rng.uniform(0.05, 25.0, size=200)
    mask = np.abs(s_arr - t_arr) > 1e-4
    s_arr, t_arr = s_arr[mask], t_arr[mask]
    d_in = np.abs(np.log(s_arr) - np.log(t_arr))
    d_act = np.abs(np.log(a_v * s_arr / (k_v + s_arr)) - np.log(a_v * t_arr / (k_v + t_arr)))
    d_inh = np.abs(np.log(a_v * k_v / (k_v + s_arr)) - np.log(a_v * k_v / (k_v + t_arr)))
    assert np.all(d_act < d_in) and np.all(d_inh < d_in)
    max_ratio_act = float(np.max(d_act / d_in))
    max_ratio_inh = float(np.max(d_inh / d_in))
    checks.append({
        "name": "thompson_metric_strict_contraction_1d",
        "passed": True,
        "max_thompson_ratio_act": round(max_ratio_act, 8),
        "max_thompson_ratio_inh": round(max_ratio_inh, 8),
    })

    # 3. Log-coordinate Jacobian strict row-diagonal dominance (Theorem thm:local, L336-L366)
    xi, b, h1, h2, a1, a2 = sp.symbols("xi b h1 h2 a1 a2", positive=True)
    sabs1 = h1 - h1 ** 2 / a1
    sabs2 = h2 - h2 ** 2 / a2
    fi = b + h1 + h2
    row_margin = -(fi / xi) + (sabs1 + sabs2) / xi
    q_i = b + h1 ** 2 / a1 + h2 ** 2 / a2
    assert sp.simplify(row_margin + q_i / xi) == 0
    checks.append({
        "name": "log_coordinate_strict_diagonal_dominance",
        "passed": True,
    })

    # 4. Forward-invariant attracting box ceiling (Lemma lem:box, L249-L259)
    d = sp.symbols("d", positive=True)
    c_i = (b + a1 + a2) / d
    rhs_top = -d * c_i + (b + h_act.subs({a: a1}) + h_inh.subs({a: a2}))
    # Substitute positive numerical values to check strict < 0
    val_top = float(rhs_top.subs({d: 2.0, b: 0.5, a1: 3.0, a2: 4.0, k: 1.5, s: 2.0}))
    assert val_top < 0.0
    checks.append({
        "name": "invariant_box_attracting_ceiling",
        "passed": True,
        "box_ceiling_drift_witness": round(val_top, 12),
    })

    # 5. Planar inhibitory toggle diagonal dominance (L587) & delay contraction bound (L669-L670)
    alpha, beta, xj = sp.symbols("alpha beta xj", positive=True)
    hi_p = alpha * beta / (beta + xj)
    dhi_p = sp.diff(hi_p, xj)
    planar_margin = -(hi_p / xi) + xj * (-dhi_p) / xi
    assert sp.simplify(planar_margin + alpha * beta ** 2 / (xi * (beta + xj) ** 2)) == 0
    # Delay bound: (1 - sk) * exp(-R) * r <= exp(-sk * r) - exp(-r) for 0 < sk < 1, 0 <= r <= R
    R_val = 4.0
    r_grid = np.linspace(0.0, R_val, 200)
    for sk_val in (0.1, 0.35, 0.7, 0.95):
        lhs = (1.0 - sk_val) * np.exp(-R_val) * r_grid
        rhs = np.exp(-sk_val * r_grid) - np.exp(-r_grid)
        assert np.all(lhs <= rhs + 1e-15)
    checks.append({
        "name": "planar_toggle_and_delay_contraction_bound",
        "passed": True,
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
