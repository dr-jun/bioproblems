"""Exact checks for §8 of TrackBEight. See the note for the analytic proof.
https://doi.org/10.1038/s41598-024-66593-x · Eqs. (1)–(2), sensitivity analysis, Theorems 1 and 3–5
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


t,c,d,i,j,z,a,b,g,f,r,k,m,w,l,p,q,h,L=s.symbols("T C D i j z a b g f r k m w l p q h L",positive=True)
F=s.Matrix([a*t*(1-b*t)-g*t-f*c*t,f*c*t+r*c*d-k*c,m-r*c*d-(w+l)*d,l*d-p*i,p*i-q*j,q*j-h*z])
E={t:0,c:0,d:m/(w+l),i:l*m/(p*(w+l)),j:l*m/(q*(w+l)),z:l*m/(h*(w+l))}
test("zero tumor branch",F.subs(E).applyfunc(s.cancel)==s.zeros(6,1))
J=F.jacobian([t,c,d,i,j,z])
zero("last row extra entry",J[5,3])
zero("chain mismatch", (p*i-q*p*j).subs(E)-(1-p)*l*m/(w+l))
R0=m*r/(k*(w+l))
zero("spectrum", (s.eye(6)*L-J.subs(E)).det()-(L-a+g)*(L+k-k*R0)*(L+w+l)*(L+p)*(L+q)*(L+h))
test("sensitivity sign",s.diff(R0,m).is_positive)
zero("mass balance",sum(F)-a*t*(1-b*t)+g*t+k*c-m+w*d+h*z)
ones={a:1,b:1,g:1,f:1,r:1,k:1,m:1,w:1,l:1,p:1,q:1,h:1}
zero("R below one",R0.subs(ones)-R(1,2))
zero("positive eigenvalue",J[0,0].subs(E).subs(ones | {a:2})-1)
zero("invariant tumor direction",F[0].subs(ones | {a:2,c:0})-t*(1-2*t))
zero("escape to positive equilibrium", F[0].subs(ones | {a:2,c:0,t:R(1,2)}))
zero("kernel initial mismatch",F[0].subs(ones | {t:1,c:1})+2)
energy_rate=F[0]+F[1]+(1-E[d]/d)*F[2]
zero("two-mode dissipation",s.cancel(energy_rate-((a-g)*t-a*b*t**2+k*(R0-1)*c-(w+l)*(d-E[d])**2/d)))
zero("weighted sum",F[0]+F[1]+F[2]+F[3]/2+F[4]/4+F[5]/8-
     (a*t*(1-b*t)-g*t-k*c+m-(w+l/2)*d-p*i/4-q*j/8-h*z/8))


payload = {
    "problem_id": "fractional-order-cancer-infection-human-4159802466593x",
    "tool": "SymPy",
    "verified": True,
    "checks": checks,
    "source_sha256": "9b899ee5387f27e837e7cd433300e8f868fce133b309e19a09871f9138f8c523",
    "reference": "Eqs. (1)–(2), sensitivity analysis, Theorems 1 and 3–5",
    "scope": "Exact calculations in section 8 of TrackBEight. See proof note for analytic steps."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
