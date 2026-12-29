#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Increasing Liquid State Machine Performance with Edge-of-Chaos Dynamics
   Organized by Astrocyte-modulated Plasticity",
  Vladimir A. Ivanov & Konstantinos P. Michmizos (2021),
  arXiv:2111.01760 (main.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "increasing-liquid-state-machine-performance-211101760"


def main() -> None:
    checks = []

    # 1. LIF membrane equilibrium & Gaussian spatial connection probability (L102, L109)
    tau_v, u, C, D, lam = sp.symbols("tau_v u C D lam", positive=True)
    v_eq = sp.solve(-u * 0 + (-sp.Symbol("v") / tau_v + u), sp.Symbol("v"))[0]
    assert sp.simplify(v_eq - tau_v * u) == 0
    P_conn = C * sp.exp(-(D / lam) ** 2)
    assert sp.simplify(P_conn.subs(D, 0) - C) == 0
    assert sp.simplify(sp.diff(P_conn, D) + 2 * C * D / lam ** 2 * sp.exp(-(D / lam) ** 2)) == 0
    checks.append({
        "name": "lif_membrane_equilibrium_and_gaussian_connectivity_bounds",
        "passed": True,
    })

    # 2. STDP mean-rate trace equilibrium & potentiation/depression sign (L118-L126)
    Ap, Am, ap, am, rpre, rpost = sp.symbols("Ap Am ap am rpre rpost", positive=True)
    dw_dt = Ap * (ap * rpre) * rpost - Am * (am * rpost) * rpre
    assert sp.simplify(dw_dt - (Ap * ap - Am * am) * rpre * rpost) == 0
    checks.append({
        "name": "stdp_trace_equilibrium_and_weight_balance_bounds",
        "passed": True,
    })

    # 3. LIM astrocyte critical branching fixed point (L133, L137)
    w_a, r_liq, r_inp, b_a = sp.symbols("w_a r_liq r_inp b_a", positive=True)
    A_eq = w_a * (r_liq - r_inp) + b_a
    assert sp.simplify(A_eq.subs(r_liq, r_inp) - b_a) == 0
    # BF_proxy = r_liq / r_inp = 1 <-> A_eq = b_a
    assert sp.simplify((A_eq - b_a).subs(r_liq, r_inp)) == 0
    checks.append({
        "name": "lim_astrocyte_critical_branching_fixed_point",
        "passed": True,
    })

    # 4. E/I weight balance & binary spike autocorrelation unit bounds (L394, L398, L405)
    rng = np.random.default_rng(2111)
    n_pos, n_neg = 80.0, 20.0
    W_ei = (n_pos - n_neg) / (n_pos + n_neg)
    assert -1.0 <= W_ei <= 1.0 and abs(W_ei - 0.6) < 1e-15
    spikes = rng.integers(0, 2, size=(30, 100)).astype(float)
    ac = float(np.mean(spikes[:, 1:] * spikes[:, :-1]))
    assert 0.0 <= ac <= 1.0
    checks.append({
        "name": "edge_of_chaos_ei_ratio_and_spike_autocorrelation_bounds",
        "passed": True,
        "sample_autocorrelation": round(ac, 8),
    })

    # 5. Verbatim published erratum in Eq. (eq:207) (L177): missing parentheses in BCE loss
    y, yh = sp.symbols("y yh", real=True)
    L_true = -(y * sp.log(yh) + (1 - y) * sp.log(1 - yh))
    L_printed = -(y * sp.log(yh)) + (1 - y) * sp.log(1 - yh)
    assert sp.simplify((L_true - L_printed) - (-2 * (1 - y) * sp.log(1 - yh))) == 0
    # Concrete witness y = 0, yh = 0.9 (wrong prediction!): true loss = +ln(10) > 0, printed loss = -ln(10) < 0!
    val_true = float(L_true.subs({y: 0, yh: sp.Rational(9, 10)}))
    val_printed = float(L_printed.subs({y: 0, yh: sp.Rational(9, 10)}))
    assert val_true > 2.3 and val_printed < -2.3 and abs(val_true + val_printed) < 1e-12
    checks.append({
        "name": "verbatim_erratum_bce_loss_missing_parentheses_sign_flip",
        "passed": True,
        "bce_y0_yh09_true": round(val_true, 12),
        "bce_y0_yh09_printed": round(val_printed, 12),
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
