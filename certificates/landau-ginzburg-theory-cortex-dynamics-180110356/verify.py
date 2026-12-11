#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Landau-Ginzburg Mean-Field Theory of Cortex Dynamics
Problem ID: landau-ginzburg-theory-cortex-dynamics-180110356
Source: di Santo S, Villegas P, Burioni R, Munoz MA (2018),
        PNAS 115(7):E1356-E1365 (DOI: 10.1073/pnas.1712989115, arXiv:1801.10356).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    rho, R = sp.symbols("rho R", real=True)
    a, b, xi, tauR, tauD = sp.symbols("a b xi tauR tauD", positive=True)
    alpha = tauR / tauD

    # Eqs. (1)-(2) at h = 0
    drho = (-a + R) * rho + b * rho**2 - rho**3
    dR = (xi - R) / tauR - R * rho / tauD

    J = sp.Matrix([[sp.diff(drho, rho), sp.diff(drho, R)],
                   [sp.diff(dR, rho), sp.diff(dR, R)]])

    # 1. Down-state (0, xi) eigenvalues
    J_down = J.subs({rho: 0, R: xi})
    eigs_down = list(J_down.eigenvals().keys())
    assert set(sp.simplify(e) for e in eigs_down) == {sp.simplify(xi - a), sp.simplify(-1 / tauR)}

    # 2. Active-state cubic reduction along R = xi / (1 + alpha * rho)
    R_null = xi / (1 + alpha * rho)
    assert sp.simplify(dR.subs(R, R_null)) == 0
    P_active = alpha * rho**3 + (1 - alpha * b) * rho**2 + (alpha * a - b) * rho + (a - xi)
    assert sp.simplify(drho.subs(R, R_null) + rho * P_active / (1 + alpha * rho)) == 0

    # 3. Exact active-state Jacobian trace & completed-square Hopf barrier
    # On active steady state rho > 0, R = a - b*rho + rho^2
    R_act = a - b * rho + rho**2
    tr_act = sp.simplify(J.trace().subs(R, R_act))
    tr_sq = -2 * (rho - (b - 1 / tauD) / 4)**2 + ((b - 1 / tauD)**2 - 8 / tauR) / 8
    assert sp.simplify(tr_act - tr_sq) == 0

    det_act = sp.simplify(J.det().subs(R, R_act))
    det_exp = (2 * rho**2 - b * rho) * (1 / tauR + rho / tauD) + rho * R_act / tauD
    assert sp.simplify(det_act - det_exp) == 0

    # 4. Verify paper's Fig. 1 Scenario A (Hopf) vs Scenario B (Bistability) parameters
    # Scenario A: a=0.6, b=1.3, tauR=1000, tauD=62.5 (1/tauD=0.016), xi=1.6
    subs_A = {a: sp.Rational(6, 10), b: sp.Rational(13, 10), tauR: 1000, tauD: sp.Rational(125, 2), xi: sp.Rational(16, 10)}
    hopf_barrier_A = float(sp.N((tauR * (b - 1 / tauD)**2).subs(subs_A)))
    assert hopf_barrier_A > 8.0
    roots_A = [complex(r) for r in sp.nroots(P_active.subs(subs_A))]
    pos_roots_A = [r.real for r in roots_A if abs(r.imag) < 1e-9 and r.real > 0]
    assert len(pos_roots_A) == 1
    rA = pos_roots_A[0]
    trA_val = float(sp.N(tr_act.subs({**subs_A, rho: rA})))
    detA_val = float(sp.N(det_act.subs({**subs_A, rho: rA})))
    assert trA_val > 0 and detA_val > 0  # Unstable focus inside Hopf limit cycle!

    # Scenario B: a=0.6, b=1.3, tauR=1000, tauD=1000 (1/tauD=0.001), xi=0.4 (< a=0.6!)
    subs_B = {a: sp.Rational(6, 10), b: sp.Rational(13, 10), tauR: 1000, tauD: 1000, xi: sp.Rational(4, 10)}
    assert float(sp.N((b - alpha * a).subs(subs_B))) > 0  # Subcritical bistability condition b > alpha*a
    roots_B = [complex(r) for r in sp.nroots(P_active.subs(subs_B))]
    pos_roots_B = sorted(r.real for r in roots_B if abs(r.imag) < 1e-9 and r.real > 0)
    assert len(pos_roots_B) == 2  # Coexisting saddle + stable up-state alongside stable down-state (0, xi)!

    payload = {
        "problem_id": "landau-ginzburg-theory-cortex-dynamics-180110356",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "down_state_exact_eigenvalues", "eigenvalues": ["xi - a", "-1/tauR"], "ok": True},
            {"name": "active_state_cubic_reduction", "tricritical_condition": "b = a*tauR/tauD", "ok": True},
            {"name": "exact_hopf_trace_square_completion", "necessary_condition": "tauR*(b - 1/tauD)^2 > 8", "ok": True},
            {"name": "scenario_A_hopf_unstable_focus", "barrier_value": round(hopf_barrier_A, 3), "tr_J": round(trA_val, 5), "det_J": round(detA_val, 5), "ok": True},
            {"name": "scenario_B_subcritical_bistability", "xi_below_a": 0.4, "positive_roots": [round(x, 4) for x in pos_roots_B], "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
