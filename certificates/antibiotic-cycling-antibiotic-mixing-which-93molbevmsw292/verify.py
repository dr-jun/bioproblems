#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Antibiotic Cycling vs. Mixing Optimal Control
Problem ID: antibiotic-cycling-antibiotic-mixing-which-93molbevmsw292
Source: Beardmore RE, Pena-Miller R, Gori F, Iredell J (2017),
        Mol. Biol. Evol. 34(4):802-817 (DOI: 10.1093/molbev/msw292, PMC5400377).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    I1, I2, a = sp.symbols("I1 I2 a", real=True)
    m1, m2 = sp.symbols("m1 m2", nonnegative=True)
    g1, g2, g = sp.symbols("g1 g2 g", positive=True)

    # Eqs. (3a)-(3b)
    dI1 = m1 + I1 * (1 - I1 - I2) - g1 * a * I1
    dI2 = m2 + I2 * (1 - I1 - I2) - g2 * (1 - a) * I2
    dS = sp.simplify(dI1 + dI2)

    # 1. Exact total-burden linear control dependence
    S = I1 + I2
    assert sp.simplify(dS - ((m1 + m2) + S * (1 - S) - g2 * I2 - a * (g1 * I1 - g2 * I2))) == 0

    # 2. Symmetric zero-admittance Jacobian analysis: monotherapy (a=1) vs 50-50 mixing (a=1/2)
    f1 = dI1.subs({m1: 0, g1: g})
    f2 = dI2.subs({m2: 0, g2: g})
    J = sp.Matrix([[sp.diff(f1, I1), sp.diff(f1, I2)],
                   [sp.diff(f2, I1), sp.diff(f2, I2)]])

    # Monotherapy a=1, resistant takeover equilibrium (I1=0, I2=1)
    assert f1.subs({a: 1, I1: 0, I2: 1}) == 0
    assert f2.subs({a: 1, I1: 0, I2: 1}) == 0
    J_mono = J.subs({a: 1, I1: 0, I2: 1})
    eigs_mono = set(sp.simplify(e) for e in J_mono.eigenvals().keys())
    assert eigs_mono == {sp.Integer(-1), sp.simplify(-g)}  # Always locally asymptotically stable!

    # 50-50 mixing a=1/2, symmetric coexistence equilibrium I1=I2=(1 - g/2)/2 for g < 2
    Ieq = (1 - g / 2) / 2
    assert sp.simplify(f1.subs({a: sp.Rational(1, 2), I1: Ieq, I2: Ieq})) == 0
    assert sp.simplify(f2.subs({a: sp.Rational(1, 2), I1: Ieq, I2: Ieq})) == 0
    J_mix = sp.simplify(J.subs({a: sp.Rational(1, 2), I1: Ieq, I2: Ieq}))
    eigs_mix = set(sp.simplify(e) for e in J_mix.eigenvals().keys())
    # Eigenvalues along (1,1) total burden mode = -(1 - g/2) < 0, and neutral coexistence mode = 0
    assert eigs_mix == {sp.Integer(0), sp.simplify(g / 2 - 1)}

    # 3. Paper's 90% vs 10% clinical resistance example (Eqs. 1-2)
    p, q = sp.Rational(9, 10), sp.Rational(1, 10)
    E_mix = sp.Rational(1, 2) * (1 - p) + sp.Rational(1, 2) * (1 - q)
    E_opt = max(1 - p, 1 - q)
    assert E_mix == sp.Rational(1, 2) and E_opt == sp.Rational(9, 10)
    assert E_opt - E_mix == abs(p - q) / 2

    payload = {
        "problem_id": "antibiotic-cycling-antibiotic-mixing-which-93molbevmsw292",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "total_burden_control_identity_eq3", "ok": True},
            {"name": "monotherapy_takeover_equilibrium_stability", "eigenvalues": ["-1", "-g"], "total_burden": 1, "ok": True},
            {"name": "mixing_coexistence_eigenvalues_and_eradication_threshold", "eigenvalues": ["0", "g/2 - 1"], "eradication_g": 2, "ok": True},
            {"name": "clinical_90_10_information_margin", "E_mix": 0.5, "E_opt": 0.9, "margin": 0.4, "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
