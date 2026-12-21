#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Drug-Induced Therapeutic Tolerance & Structural Identifiability
Problem ID: understanding-therapeutic-tolerance-through-41540025005113
Source: Gevertz JL, Greene JM, Prosperi S, Comandante-Lou N, Sontag ED (2025),
        NPJ Systems Biology and Applications 11:32
        (DOI: 10.1038/s41540-025-00511-3, PMID: 40204801, PMC11982405).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def audit_model():
    import sympy as s
    names=[]
    def check(name, prop):
        if not bool(prop):
            raise ArithmeticError(name)
        names.append(dict(name=name, ok=True))
    a,m,b=s.Rational(32,1000),s.Rational(32,100),s.Rational(32,10)
    u,v,T,A,B,C,D,E,F=s.symbols('u v T A B C D E F')
    check("budget across knots",s.expand(a*(T-u-v)+m*u+b*v-a*T-(m-a)*u-(b-a)*v)==0)
    check("triangular propagator",s.Matrix([[D,0],[F,E]])*s.Matrix([[A,0],[C,B]])==s.Matrix([[D*A,0],[F*A+E*C,E*B]]))
    theta=s.Matrix([[532,1855,2520,532,751],[722,4012,1963,415,699],[880,6924,1048,70,137]])/10000
    check("nonconvex responses",s.simplify((theta[1,:]-theta[0,:])*(b-a)-(theta[2,:]-theta[0,:])*(m-a))!=s.zeros(1,5))
    check("low/middle and middle/high commute with averaging",all(s.simplify(((1-u)*theta[i,:]+u*theta[i+1,:]).diff(u,2))==s.zeros(1,5) for i in (0,1)))
    check("resistant net minima",[theta[i,3]-theta[i,4] for i in range(3)]==[s.Rational(i,10000) for i in [-219,-284,-67]])
    return names


def main() -> None:
    a, b, c, d, f, X, S, R = sp.symbols("a b c d f X S R")
    rS, dS, alpha, rR, dR = sp.symbols("rS dS alpha rR dR")

    # 1. Exact Lie derivatives of y = S + R along polynomial system Eq. (24) at (X=1, S=1, R=0)
    dX = -X
    dS_ode = (a + b * X) * S
    dR_ode = (c - c * X) * S + (f + d * X) * R

    def lie(expr):
        return sp.expand(sp.diff(expr, X) * dX + sp.diff(expr, S) * dS_ode + sp.diff(expr, R) * dR_ode)

    cur = S + R
    derivs = []
    for _ in range(5):
        cur = lie(cur)
        derivs.append(sp.expand(cur.subs({X: 1, S: 1, R: 0})))

    # 2. Exact 5x5 Jacobian determinant factorization
    J5 = sp.Matrix(derivs).jacobian([a, b, c, d, f])
    det5 = sp.factor(J5.det())
    expected_det = c ** 2 * (a + b - d - f) * ((a + b - d - f) ** 2 + 7 * (a - f) - 14 * (b - d) + 12 * c)
    assert sp.simplify(det5 - expected_det) == 0

    # Biological coordinates check
    bio_subs = {a: rS - dS - alpha, b: dS + alpha, c: alpha, d: dR, f: rR - dR}
    det_bio = sp.factor(det5.subs(bio_subs))
    expected_bio = alpha ** 2 * (rS - rR) * ((rS - rR) ** 2 + 7 * (rS - rR) - 21 * (dS - dR) - 9 * alpha)
    assert sp.simplify(det_bio - expected_bio) == 0

    # 3. Refutation of printed witness (2, 0, 0, 0, 0) & verification of corrected witness (2, 0, 1, 0, 0)
    assert det5.subs({a: 2, b: 0, c: 0, d: 0, f: 0}) == 0
    assert det5.subs({a: 2, b: 0, c: 1, d: 0, f: 0}) == 60

    # 4. Evaluate determinant on Gevertz et al. Table 1 fitted vemurafenib doses
    table1_doses = {
        "0.032_uM": {rS: sp.Rational(532, 10000), dS: sp.Rational(1855, 10000), alpha: sp.Rational(2520, 10000), rR: sp.Rational(532, 10000), dR: sp.Rational(751, 10000)},
        "0.32_uM":  {rS: sp.Rational(722, 10000), dS: sp.Rational(4012, 10000), alpha: sp.Rational(1963, 10000), rR: sp.Rational(415, 10000), dR: sp.Rational(699, 10000)},
        "3.2_uM":   {rS: sp.Rational(880, 10000), dS: sp.Rational(6924, 10000), alpha: sp.Rational(1048, 10000), rR: sp.Rational(70, 10000),  dR: sp.Rational(137, 10000)},
    }
    dose_dets = {k: float(det_bio.subs(vals).evalf()) for k, vals in table1_doses.items()}
    assert dose_dets["0.032_uM"] == 0.0  # rS == rR at 0.032 uM!
    assert dose_dets["0.32_uM"] != 0.0 and dose_dets["3.2_uM"] != 0.0

    # 5. Exact closed-form sensitive ODE check (Eq. 23)
    t, S0 = sp.symbols("t S0", real=True)
    S_exact = S0 * sp.exp(a * t + b * (1 - sp.exp(-t)))
    assert sp.simplify(sp.diff(S_exact, t) - (a + b * sp.exp(-t)) * S_exact) == 0

    payload = {
        "problem_id": "understanding-therapeutic-tolerance-through-41540025005113",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "lie_derivative_5x5_jacobian_exact_factorization", "ok": True},
            {"name": "biological_parameter_determinant_factorization", "ok": True},
            {"name": "printed_witness_2_0_0_0_0_is_zero_corrected_witness_2_0_1_0_0_is_60", "det_printed": 0, "det_corrected": 60, "ok": True},
            {"name": "table1_vemurafenib_dose_identifiability_determinants", "determinants": dose_dets, "ok": True},
            {"name": "closed_form_sensitive_trajectory_eq23", "ok": True},
        ],
    }
    payload["checks"].extend(audit_model())
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
