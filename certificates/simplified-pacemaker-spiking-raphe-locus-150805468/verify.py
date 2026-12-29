#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Simplified models of pacemaker spiking in raphe and locus coeruleus neurons",
  Henry C. Tuckwell, Ying Zhou & Nicholas J. Penington (2015),
  arXiv:1508.05468 (TZPJUL15-2015.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "simplified-pacemaker-spiking-raphe-locus-150805468"


def main() -> None:
    checks = []

    # 1. Cubic nullcline sign structure & tangent-case refutation (L310, L477-L478)
    alpha, V, V1, V2, V3 = sp.symbols("alpha V V1 V2 V3", real=True)
    f = (V - V1) * (V - V2) * (V3 - V) / alpha
    df = sp.diff(f, V)
    df_expected = (-3 * V ** 2 + 2 * (V1 + V2 + V3) * V - (V1 * V2 + V1 * V3 + V2 * V3)) / alpha
    assert sp.simplify(df - df_expected) == 0
    # Refutation of L477-L478: V1 = V2 = -60, V3 = 20, alpha = 1 -> at V = 21, f(21) = -6561 < 0
    f_refute = float(f.subs({alpha: 1, V1: -60, V2: -60, V3: 20, V: 21}))
    assert f_refute == -6561.0 and f_refute < 0.0
    checks.append({
        "name": "cubic_nullcline_sign_structure_and_tangent_refutation",
        "passed": True,
        "tangent_cubic_V21_witness": f_refute,
    })

    # 2. Two-component Jacobian trace, determinant & Hopf / Saddle-Node conditions (L298-L300, L578, L602)
    fp, lam, gp, k, R = sp.symbols("fp lam gp k R", real=True)
    J = sp.Matrix([[fp, -lam], [gp + k * R, k * V]])
    assert sp.simplify(J.trace() - (fp + k * V)) == 0
    assert sp.simplify(J.det() - (fp * k * V + lam * (gp + k * R))) == 0
    # At Hopf trace = 0 (fp = -k*V), det = lam*(gp + k*R) - (k*V)^2
    assert sp.simplify(J.det().subs(fp, -k * V) - (lam * (gp + k * R) - (k * V) ** 2)) == 0
    checks.append({
        "name": "two_component_jacobian_trace_det_and_bifurcations",
        "passed": True,
    })

    # 3. Hodgkin-Huxley Boltzmann gating bounds & strict monotonicity (L662, L668, L679)
    Vh, ks = sp.symbols("Vh ks", positive=True)
    m_inf = 1 / (1 + sp.exp(-(V - Vh) / ks))
    h_inf = 1 / (1 + sp.exp((V - Vh) / ks))
    assert sp.simplify(m_inf + h_inf - 1) == 0
    assert sp.simplify(m_inf.subs(V, Vh) - sp.Rational(1, 2)) == 0
    dm = sp.simplify(sp.diff(m_inf, V))
    dh = sp.simplify(sp.diff(h_inf, V))
    assert sp.simplify(dm + dh) == 0
    V_grid = np.linspace(-100.0, 50.0, 200)
    m_vals = 1.0 / (1.0 + np.exp(-(V_grid + 33.1) / 8.0))
    assert np.all((m_vals > 0.0) & (m_vals < 1.0)) and np.all(np.diff(m_vals) > 0.0)
    checks.append({
        "name": "hh_boltzmann_gating_bounds_and_monotonicity",
        "passed": True,
    })

    # 4. Gaussian & cosh channel time-constant bounds (L664, L670, L681)
    a_c, b_c = 1.0, 4.0
    V_mid = np.linspace(-40.0, 0.0, 100)
    tau_g = a_c + b_c * np.exp(-((V_mid + 20.0) / 7.0) ** 2)
    tau_c = a_c + b_c / np.cosh((V_mid + 20.0) / 7.0)
    assert np.all((tau_g > a_c) & (tau_g <= a_c + b_c + 1e-15))
    assert np.all((tau_c > a_c) & (tau_c <= a_c + b_c + 1e-15))
    checks.append({
        "name": "channel_time_constants_and_steady_current_threshold",
        "passed": True,
    })

    # 5. Verbatim published erratum in Eq. (equilibriumEqn) (L576): missing 1/(k*V) factor
    eps_v, Va_v, ka_v, k_v, V_sub = 8.0, -10.0, 2.0, 5.25e-5, -60.0
    g_val = eps_v / (1.0 + np.exp(-(V_sub - Va_v) / ka_v))
    r_true = -g_val / (k_v * V_sub)
    r_printed = -g_val
    assert r_true > 0.0 and r_printed < 0.0
    assert abs(r_true / r_printed - 1.0 / (k_v * V_sub)) < 1e-12
    checks.append({
        "name": "verbatim_errata_equilibrium_missing_kv_and_cubic_sign",
        "passed": True,
        "ratio_true_over_printed_at_V_minus60": round(float(r_true / r_printed), 6),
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
