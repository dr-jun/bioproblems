"""TrackBNine · Eqs. 1–2, 23–30
https://pmc-oa-opendata.s3.amazonaws.com/PMC12913912.1/PMC12913912.1.xml
The analytic steps and the precise scope of these exact checks are in the proof note.
"""
import hashlib
import json
from pathlib import Path

import sympy as s

R = s.Rational
checks = {}


def check(key, value):
    if key in checks or not bool(value):
        raise AssertionError(key)
    checks[key] = True


def zero(key, value):
    check(key, s.simplify(value) == 0)


t,x,y,a,b,k,r = s.symbols("t x y a b k r", positive=True)
q = s.Function("q")(t)
A = s.Function("A")(t)
B = s.Function("B")(t)
for i,c in enumerate([A+B,A,B,s.Integer(0)],1):
    X=x*s.exp(r*q-c)
    zero("clock equation "+str(i),s.diff(X,t)-X*(r*s.diff(q,t)-s.diff(c,t)))
zero("resistant logistic clock",s.diff(s.log(x/(k-x)),x)*r*x*(1-x/k)-r)
zero("two-drug contact range", (a+b)*(x+y)-a*x-a*y-b*x-b*y)
# Equal rates, initial quarters, k=2, cap=1, both maximal strengths 0.51.
M=R(51,100)
check("strict initial inward option", R(1,2)-M<0)
check("all controls fail before one", (1+R(1,2)-2*M+2*(1+R(1,2)-M)+R(25,16))/4>1)
check("printed lower exceeds one",s.log(7)>1)
zero("resistant at printed lower",2/(1+7*s.exp(-s.log(7)))-1)
zero("resistant upper",R(1,4)*s.exp(s.log(4))-1)

payload = {
    "tool": "SymPy", "problem_id": "optimal-control-theory-method-designing-4154002500613y", "verified": True,
    "checks": checks, "source_sha256": "beb75e30fdba7d36aca603922fe6d0be893d6a918baafc4f381aaa91a050bb2e",
    "reference": "Eqs. 1–2, 23–30",
    "scope": "Exact calculations in TrackBNine, section 3. See the written argument for limit passages."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
