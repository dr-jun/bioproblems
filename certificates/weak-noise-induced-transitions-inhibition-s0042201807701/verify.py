#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: FitzHugh-Nagumo Weak-Noise Stochastic Sensitivity & Published Audit
Problem ID: weak-noise-induced-transitions-inhibition-s0042201807701
Source: Yamakou ME, Jost J (2018),
        Biological Cybernetics 112(5):445-463, DOI 10.1007/s00422-018-0770-1, PMC6153713.
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    a, b, c, eps, f, eg = sp.symbols("a b c eps f eg", real=True)
    # 1. General exact Lyapunov matrix Omega solving J_0 Omega + Omega J_0^T + G = 0 (Eqs. 9-10)
    J0 = sp.Matrix([[-a, -1], [b * eps, -c * eps]])
    G0 = sp.Matrix([[1, 0], [0, 0]])
    denom = 2 * (a + c * eps) * (a * c + b)
    Om_gen = sp.Matrix([
        [(a * c + b + c**2 * eps) / denom, b * c * eps / denom],
        [b * c * eps / denom, b**2 * eps / denom],
    ])
    assert sp.simplify(J0 * Om_gen + Om_gen * J0.T + G0) == sp.zeros(2, 2)
    assert sp.simplify(Om_gen.det() - b**2 * eps / (4 * (a + c * eps) ** 2 * (a * c + b))) == 0

    # Specialize to Yamakou & Jost (2018): a = -1/20, b = 1, c = 2
    Om_spec = sp.simplify(Om_gen.subs({a: sp.Rational(-1, 20), b: 1, c: 2}))
    Om_pub = sp.Matrix([
        [(4 * eps + sp.Rational(9, 10)) / (sp.Rational(36, 10) * eps - sp.Rational(9, 100)),
         eps / (sp.Rational(18, 10) * eps - sp.Rational(45, 1000))],
        [eps / (sp.Rational(18, 10) * eps - sp.Rational(45, 1000)),
         eps / (sp.Rational(36, 10) * eps - sp.Rational(9, 100))],
    ])
    assert sp.simplify(Om_spec - Om_pub) == sp.zeros(2, 2)

    Om_inv_pub = sp.Matrix([
        [4 * eps - sp.Rational(1, 10), -8 * eps + sp.Rational(2, 10)],
        [-8 * eps + sp.Rational(2, 10), (16 * eps**2 + sp.Rational(32, 10) * eps - sp.Rational(9, 100)) / eps],
    ])
    assert sp.simplify(Om_pub * Om_inv_pub - sp.eye(2)) == sp.zeros(2, 2)

    # 2. Eigenvalues Eq. (12) and Audit of Eq. (13) Eigenvectors
    D = sp.sqrt(25 * eps**2 + sp.Rational(54, 10) * eps + sp.Rational(81, 100))
    lam1 = (5 * eps + sp.Rational(9, 10) - D) / (sp.Rational(72, 10) * eps - sp.Rational(18, 100))
    lam2 = (5 * eps + sp.Rational(9, 10) + D) / (sp.Rational(72, 10) * eps - sp.Rational(18, 100))
    assert sp.simplify(lam1 + lam2 - Om_pub.trace()) == 0
    assert sp.simplify(lam1 * lam2 - Om_pub.det()) == 0

    U1_corr = sp.Matrix([sp.Rational(2, 10) * eps / (-3 * eps - sp.Rational(9, 10) - D), sp.Rational(1, 20)])
    U2_corr = sp.Matrix([sp.Rational(2, 10) * eps / (-3 * eps - sp.Rational(9, 10) + D), sp.Rational(1, 20)])
    assert sp.simplify(Om_pub * U1_corr - lam1 * U1_corr) == sp.zeros(2, 1)
    assert sp.simplify(Om_pub * U2_corr - lam2 * U2_corr) == sp.zeros(2, 1)

    # Refute published Eq. (13) at exact rational witness eps = 1/5 (D = 17/10)
    U1_pub = sp.Matrix([sp.Rational(4, 100) * eps / (-sp.Rational(3, 10) * eps - sp.Rational(9, 10) - D), sp.Rational(1, 20)])
    assert D.subs(eps, sp.Rational(1, 5)) == sp.Rational(17, 10)
    res_pub = sp.simplify((Om_pub * U1_pub - lam1 * U1_pub).subs(eps, sp.Rational(1, 5)))
    assert res_pub[0] != 0 and res_pub[1] != 0

    # 3. Slow-fast fold points & Hopf elimination Eq. (A.23)
    v_minus = (a + 1) / 3 - sp.sqrt(a**2 - a + 1) / 3
    v_plus = (a + 1) / 3 + sp.sqrt(a**2 - a + 1) / 3
    assert sp.simplify(-3 * v_minus**2 + 2 * (a + 1) * v_minus - a) == 0
    assert sp.simplify(-3 * v_plus**2 + 2 * (a + 1) * v_plus - a) == 0
    r = b / c
    eq_sq = sp.Rational(1, 4) * (a - 1) ** 4 + (3 * r - eps * c) ** 2 - (a - 1) ** 2 * (3 * r - eps * c) - (
        sp.Rational(1, 4) * (a - 1) ** 2 * (a + 1) ** 2 - (a + 1) ** 2 * r
    )
    eq_A23 = (a - 1) ** 2 * (-a - 2 * r) + 4 * a * r + 9 * r**2 + eps**2 * c**2 - eps * (-(a - 1) ** 2 * c + 6 * b)
    assert sp.simplify(eq_sq - eq_A23) == 0

    # 4. Audit of Eqs. (20)-(21)/(24)/(30): tangent matrix P_pub vs true normal projector P_perp = q q^T
    s = f**2 + eg**2
    v_tan = sp.Matrix([f, eg])
    P_pub = v_tan * v_tan.T
    assert sp.simplify(P_pub * v_tan - s * v_tan) == sp.zeros(2, 1)
    q_norm = sp.Matrix([-eg, f]) / sp.sqrt(s)
    P_perp = sp.simplify(q_norm * q_norm.T)
    assert sp.simplify(P_perp * P_perp - P_perp) == sp.zeros(2, 2)
    assert sp.simplify(P_perp * v_tan) == sp.zeros(2, 1)
    beta_t = eg**2 / s
    assert sp.simplify(P_perp * G0 * P_perp - beta_t * P_perp) == sp.zeros(2, 2)

    payload = {
        "problem_id": "weak-noise-induced-transitions-inhibition-s0042201807701",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "general_lyapunov_solution_and_eq11_eq16_exact_match",
                "spd_iff": "eps > -a/c (1/40 at a=-0.05, b=1, c=2)",
                "ok": True,
            },
            {
                "name": "published_eq13_eigenvector_erratum_and_exact_fix",
                "rational_witness_eps": "1/5 (sqrt = 17/10)",
                "pub_eq13_residual_at_eps_1_5": [str(res_pub[0]), str(res_pub[1])],
                "corrected_formula": "(0.2*eps / (-3*eps - 0.9 -/+ D), 0.05)^T",
                "ok": True,
            },
            {
                "name": "published_eq20_eq21_tangent_vs_normal_projector_audit",
                "P_pub_action_on_velocity": "||v||^2 * v != 0 (tangent, not orthogonal)",
                "P_perp_properties": "P_perp^2 = P_perp, P_perp v = 0, P_perp G P_perp = beta(t) P_perp",
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
