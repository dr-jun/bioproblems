"""Exact checks for §2 of TrackBEight. See the note for the analytic proof.
https://arxiv.org/abs/2403.00340 · Model equations, bifurcation propositions at zero input and at critical input
"""
import hashlib
import json
from pathlib import Path

import sympy as s

R = s.Rational
checks = {}


def test(label, result):
    if label in checks or not bool(result):
        raise AssertionError(label)
    checks[label] = True


def zero(label, value):
    test(label, s.simplify(value) == 0)


x,y,z,r,a,g,d,j,k,t,I,K,L = s.symbols("x y z r a g d j k t I K L",positive=True)
F = s.Matrix([r*x*(y+z-k),y*(g-a*x),j-z*(a*x+d)])
J = F.jacobian([x,y,z])
X, Z = (j/k-d)/a, j/(g+d)
P = {x:X,y:0,z:k}
Q = {x:g/a,y:k-Z,z:Z}
for label, eq in (("free",P),("coexist",Q)):
    test(label+" equilibrium", F.subs(eq).applyfunc(s.cancel)==s.zeros(3,1))
    cp = (s.eye(3)*L-J.subs(eq)).det()
    expected = ((L-g+a*X)*(L**2+j*L/k+a*r*k*X) if eq==P else
                L**3+(g+d)*L**2+r*g*k*L+r*g*(k-Z)*(g+d))
    zero(label+" characteristic polynomial", cp-expected)
    W = a*(1-eq[x]/x)*F[0]+r*(1-eq[y]/y)*F[1]+r*(1-eq[z]/z)*F[2]
    zero(label+" dissipation", W+r*j*(z-eq[z])**2/(z*eq[z])-(r*y*(g-a*X) if eq==P else 0))
crit = K*t*(g+d)/(1+t*(g+d))
e = (g-a*X).subs({j:I/t,k:K-I})
zero("critical crossing", e.subs(I,crit))
zero("transversality", s.diff(e,I)+K/(t*(K-I)**2))
zero("threshold branch slopes", s.diff((k-Z).subs({j:I/t,k:K-I}),I)+1+1/(t*(g+d)))
zero("zero input cubic", ((s.eye(3)*L-J.subs(Q)).det()).subs(j,0)-(L+g+d)*(L**2+r*g*k))
zero("zero input first integral", (a*(1-g/(a*x))*F[0]+r*(1-k/y)*F[1]).subs(z,0))
zero("zero CAR and leukemia stay absent", sum(F[:2]).subs({x:0,y:0}))
zero("source nominal critical input",crit.subs({g:R(1,5),d:R(1,45),t:4,K:5000000000})-R(40000000000,17))


payload = {
    "problem_id": "understanding-role-cells-car-cell-240300340",
    "tool": "SymPy",
    "verified": True,
    "checks": checks,
    "source_sha256": "7348267076e3a269954d6ad985ced9b1771f9597254abb51cddc0bc6a4b77b72",
    "reference": "Model equations, bifurcation propositions at zero input and at critical input",
    "scope": "Exact calculations in section 2 of TrackBEight. See proof note for analytic steps."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
