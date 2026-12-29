#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Dissecting emerging slow rhythms in delay-coupled neural oscillators",
  Xinxin Qie, Matteo Martin, Shenquan Liu & Morten Gram Pedersen (2026),
  arXiv:2606.20733 (ex_article.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "dissecting-emerging-slow-rhythms-delay-260620733"


def main() -> None:
    checks = []

    # 1. Ring phase-difference in-phase & splay equilibria (Eq. 6)
    g, eta, d = sp.symbols("g eta d", real=True)
    H = sp.Function("H")
    def ring_dot(d12, d1N, d1jm1, d1j, d1jp1):
        return g * (H(-d12 - eta) + H(-d1N - eta) - H(d1j - d1jm1 - eta) - H(d1j - d1jp1 - eta))

    assert sp.simplify(ring_dot(0, 0, 0, 0, 0)) == 0
    assert sp.simplify(ring_dot(d, -d, 0, d, 2 * d)) == 0
    checks.append({
        "name": "ring_inphase_and_splay_sync_invariance",
        "passed": True,
    })

    # 2. FHN sigmoidal synaptic coupling bounds & reversal sign (Eqs. 8-9)
    v_th, v_rev = 0.0, -1.5
    vs = np.linspace(-0.3, 0.3, 301)
    gammas = 1.0 / (1.0 + np.exp(-100.0 * (vs - v_th)))
    assert np.all(gammas > 0.0) and np.all(gammas < 1.0)
    assert np.all(np.diff(gammas) > 0.0)
    assert (v_rev - (-2.0)) * (1.0 / (1.0 + np.exp(-100.0 * (0.1 - v_th)))) > 0.0
    assert (v_rev - (0.5)) * (1.0 / (1.0 + np.exp(-100.0 * (0.1 - v_th)))) < 0.0
    checks.append({
        "name": "fhn_synaptic_coupling_bounds_and_reversal",
        "passed": True,
    })

    # 3. Morris-Lecar hyperbolic gating & unimodal time constant (Eq. 12)
    V_w, s_w = 2.0, 15.0
    V_grid = np.linspace(-80.0, 80.0, 1001)
    gate = 0.5 * (1.0 + np.tanh((V_grid - V_w) / s_w))
    tau_w = 1.0 / np.cosh((V_grid - V_w) / (2.0 * s_w))
    assert np.all(gate > 0.0) and np.all(gate < 1.0)
    assert np.all(tau_w > 0.0) and np.all(tau_w <= 1.0 + 1e-15)
    assert abs(1.0 / np.cosh(0.0) - 1.0) < 1e-15
    assert abs((1.0 / np.cosh(10.0 / (2.0 * s_w))) - (1.0 / np.cosh(-10.0 / (2.0 * s_w)))) < 1e-15
    checks.append({
        "name": "morris_lecar_gating_and_time_constant",
        "passed": True,
    })

    # 4. Montbrio-Pazo-Roxin 3-population mean-field equilibrium (Eq. 15)
    delta, tauM, pi_s, r = sp.symbols("delta tauM pi_s r", positive=True)
    v_eq = -delta / (2 * tauM * pi_s * r)
    r_dot = (delta / (tauM * pi_s) + 2 * r * v_eq) / tauM
    assert sp.simplify(r_dot) == 0
    assert float(v_eq.subs({delta: 1.0, tauM: 10.0, pi_s: np.pi, r: 0.5})) < 0.0
    checks.append({
        "name": "mpr_mean_field_equilibrium",
        "passed": True,
    })

    # 5. Verbatim audit of Eq. (11) subscript mismatch I_K(V_i, w_j) = g_K w_j (V_j - E_K)
    gK, wj, Vi, Vj, EK = sp.symbols("gK wj Vi Vj EK", real=True)
    diff_IK = sp.expand(gK * wj * (Vi - EK) - gK * wj * (Vj - EK))
    assert sp.simplify(diff_IK - gK * wj * (Vi - Vj)) == 0
    witness_diff = float(diff_IK.subs({gK: 8.0, wj: 0.5, Vi: -40.0, Vj: -60.0, EK: -84.0}))
    assert witness_diff == 80.0
    checks.append({
        "name": "verbatim_audit_eq11_subscript_mismatch",
        "passed": True,
        "witness_current_mismatch": witness_diff,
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
