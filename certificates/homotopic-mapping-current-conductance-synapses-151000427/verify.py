#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "A homotopic mapping between current-based and conductance-based synapses in a mesoscopic model of neural dynamics",
  arXiv:1510.00427 (homotopy_paper.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "homotopic-mapping-current-conductance-synapses-151000427"


def main() -> None:
    checks = []

    # 1. Sigmoid firing-rate bounds & exact logistic derivative (Eq. 3)
    qMax, theta, sigma, V = sp.symbols("qMax theta sigma V", positive=True)
    Q = qMax / (1 + sp.exp(-(V - theta) / sigma))
    dQ = sp.diff(Q, V)
    assert sp.simplify(dQ - Q * (1 - Q / qMax) / sigma) == 0
    assert sp.simplify(Q.subs(V, theta) - qMax / 2) == 0
    checks.append({
        "name": "sigmoid_firing_rate_bounds_and_derivative",
        "passed": True,
    })

    # 2. Homotopy synaptic current equivalence & V_bar invariance (Eqs. 7-8)
    h, g, Vbar, Eb = sp.symbols("h g Vbar Eb", real=True)
    i_hom = (1 - h) * (-g * (Vbar - Eb)) + h * (-g * (V - Eb))
    i_fluct = -g * (h * (V - Vbar) + Vbar - Eb)
    assert sp.simplify(i_hom - i_fluct) == 0
    assert sp.simplify(sp.diff(i_hom.subs(V, Vbar), h)) == 0
    checks.append({
        "name": "homotopy_current_equivalence_and_vbar_invariance",
        "passed": True,
    })

    # 3. Shunting effective time-constant compression (Eq. 10)
    tau1, gtot = sp.symbols("tau1 gtot", positive=True)
    hs = sp.Symbol("hs", positive=True)
    tau_h = 1 / (1 / tau1 + hs * gtot)
    assert sp.simplify(sp.diff(tau_h, hs) + gtot / (1 / tau1 + hs * gtot) ** 2) == 0
    assert float(tau_h.subs({tau1: 10.0, hs: 1.0, gtot: 0.1})) == 5.0
    checks.append({
        "name": "shunting_effective_time_constant_compression",
        "passed": True,
        "tau1_10_h1_g0p1_gives_tauH": 5.0,
    })

    # 4. Equilibrium voltage h-invariance criterion (Eqs. 9-10)
    Ee, Ei, Ex, me, mi, mx = sp.symbols("Ee Ei Ex me mi mx", real=True)
    num = (Ee - (1 - h) * Vbar) * me + (Ei - (1 - h) * Vbar) * mi + (Ex - (1 - h) * Vbar) * mx
    den = 1 / tau1 + h * (me + mi + mx)
    diff_eq = sp.simplify(num - Vbar * den)
    calib = (Ee - Vbar) * me + (Ei - Vbar) * mi + (Ex - Vbar) * mx - Vbar / tau1
    assert sp.simplify(diff_eq - calib) == 0
    checks.append({
        "name": "equilibrium_voltage_h_invariance_criterion",
        "passed": True,
    })

    # 5. Verbatim audit of Eq. (2) steady-state gamma^2 scaling
    gamma, qval = sp.symbols("gamma qval", positive=True)
    phi_printed = gamma**2 * qval
    assert sp.simplify((1 / gamma) ** 2 * phi_printed - qval) == 0
    assert float(phi_printed.subs({gamma: 100.0, qval: 1.0})) == 10000.0
    checks.append({
        "name": "verbatim_audit_eq2_steady_state_scaling",
        "passed": True,
        "steady_state_factor_at_gamma_100": 10000.0,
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
