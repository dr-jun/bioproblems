#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Personalized Alzheimer's Anti-Amyloid-beta 5D ODE & Pontryagin Adjoint System
Problem ID: optimal-anti-amyloid-beta-therapy-nalpcbi1010481 (Hao, Lenhart & Petrella 2022, PLOS Comput. Biol.)

Symbolically verifies:
1. Exact analytical logistic solution Eq. (2) satisfies the uncontrolled amyloid-beta ODE Eq. (1).
2. Exact 5D Pontryagin Hamiltonian H and all 5 costate adjoint equations d(Lambda_i)/dt = -dH/dx_i (Eq. 12).
3. Exact stationarity dH/du = 2*eps*u - Lambda_1*A_beta = 0, strict convexity d^2H/du^2 = 2*eps > 0,
   and exact box-projection correction min(u_max, max(0, Lambda_1*A_beta/(2*eps))) vs printed Eq. (14).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    t, T0 = sp.symbols("t T0", real=True)
    lamA, KA, A0 = sp.symbols("lamA KA A0", positive=True)

    # 1. Exact logistic solution Eq. (2) of Eq. (1)
    C1 = KA / A0 - 1
    A_sol = KA / (C1 * sp.exp(-lamA * (t - T0)) + 1)
    lhs = sp.diff(A_sol, t)
    rhs = lamA * A_sol * (1 - A_sol / KA)
    assert sp.simplify(lhs - rhs) == 0
    assert sp.simplify(A_sol.subs(t, T0) - A0) == 0

    # 2. Full 5D biomarker cascade ODE + Pontryagin Hamiltonian & adjoints (Eqs. 10-13)
    A, tauP, tauO, N, C, u = sp.symbols("A tauP tauO N C u", real=True)
    L1, L2, L3, L4, L5 = sp.symbols("L1 L2 L3 L4 L5", real=True)
    lamTau, KTau, lamTauO = sp.symbols("lamTau KTau lamTauO", positive=True)
    lamNTauO, lamNTauP, KN = sp.symbols("lamNTauO lamNTauP KN", positive=True)
    lamCN, lamCTau, KC = sp.symbols("lamCN lamCTau KC", positive=True)
    eps0, gamma = sp.symbols("eps0 gamma", positive=True)

    eps = eps0 * A * sp.exp(-gamma * t)
    g1 = lamA * A * (1 - A / KA) - u * A
    g2 = lamTau * A * (1 - tauP / KTau)
    g3 = lamTauO
    g4 = (lamNTauO * tauO + lamNTauP * tauP) * (1 - N / KN)
    g5 = (lamCN * N + lamCTau * tauP) * (1 - C / KC)

    H = C + eps * u**2 + L1 * g1 + L2 * g2 + L3 * g3 + L4 * g4 + L5 * g5

    # Exact Pontryagin adjoint equations dLambda_i/dt = -dH/dx_i (Eq. 12)
    adj1 = sp.simplify(-sp.diff(H, A))
    adj2 = sp.simplify(-sp.diff(H, tauP))
    adj3 = sp.simplify(-sp.diff(H, tauO))
    adj4 = sp.simplify(-sp.diff(H, N))
    adj5 = sp.simplify(-sp.diff(H, C))

    exp_adj1 = -eps0 * sp.exp(-gamma * t) * u**2 + (2 * lamA * A / KA - lamA + u) * L1 - lamTau * (1 - tauP / KTau) * L2
    exp_adj2 = lamTau * A / KTau * L2 - lamNTauP * (1 - N / KN) * L4 - lamCTau * (1 - C / KC) * L5
    exp_adj3 = -lamNTauO * (1 - N / KN) * L4
    exp_adj4 = (lamNTauO * tauO + lamNTauP * tauP) / KN * L4 - lamCN * (1 - C / KC) * L5
    exp_adj5 = -1 + (lamCN * N + lamCTau * tauP) / KC * L5

    assert sp.simplify(adj1 - exp_adj1) == 0
    assert sp.simplify(adj2 - exp_adj2) == 0
    assert sp.simplify(adj3 - exp_adj3) == 0
    assert sp.simplify(adj4 - exp_adj4) == 0
    assert sp.simplify(adj5 - exp_adj5) == 0

    # 3. Control optimality & strict convexity (Eq. 13)
    dH_du = sp.simplify(sp.diff(H, u))
    d2H_du2 = sp.simplify(sp.diff(H, u, 2))
    assert sp.simplify(dH_du - (2 * eps * u - A * L1)) == 0
    assert sp.simplify(d2H_du2 - 2 * eps) == 0

    u_interior = sp.solve(sp.Eq(dH_du, 0), u)[0]
    assert sp.simplify(u_interior - L1 * A / (2 * eps)) == 0

    # Verify box-projection order: min(umax, max(0, c)) gives 0 when c<0, c when 0<=c<=umax, umax when c>umax
    # (whereas printed Eq. 14's swapped max(umax, min(0, c)) always returns umax!).
    umax = sp.Rational(2, 100)
    for c_val, expected in [(sp.Rational(-1, 100), sp.Integer(0)), (sp.Rational(1, 100), sp.Rational(1, 100)), (sp.Rational(5, 100), umax)]:
        proj = min(umax, max(sp.Integer(0), c_val))
        assert proj == expected

    payload = {
        "problem_id": "optimal-anti-amyloid-beta-therapy-nalpcbi1010481",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "logistic_analytical_solution_eq1_eq2", "initial_condition": "A(T0)=A0", "ok": True},
            {"name": "pontryagin_5d_adjoint_system_eq12", "adjoints_verified": 5, "ok": True},
            {"name": "hamiltonian_strict_convexity_eq13", "d2H_du2": "2*eps > 0", "ok": True},
            {"name": "box_projection_ordering_eq14_fix", "formula": "min(u_max, max(0, L1*A/(2*eps)))", "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
