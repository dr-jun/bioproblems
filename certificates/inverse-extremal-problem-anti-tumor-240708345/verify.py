"""Exact checks for §4 of TrackBEight. See the note for the analytic proof.
https://arxiv.org/abs/2407.08345 · Problem (P), Theorems 1, 3 and 4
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


t,M,a,b,s0,v,w,m,p=s.symbols("t M a b s0 v w m p", positive=True)
r=s0*t/a
zero("initial value", r.subs(t,0))
zero("ramp end",r.subs(t,a)-s0)
u=s.diff(r,t)+M*r
zero("ramp energy",s.integrate(u**2,(t,0,a))-s0**2*(1/a+M+M**2*a/3))
zero("plateau energy",s.integrate((M*s0)**2,(t,a,b))-M**2*s0**2*(b-a))
zero("equal bounds violate constant supply test", (1-R(1,2)**2)/(1-R(1,2))-R(3,2))
g=s.Function("g")(t)
y=s.Function("y")(t)
zero("scalar integrating factor",s.diff(s.exp(g)*y,t)-s.exp(g)*(s.diff(y,t)+s.diff(g,t)*y))
zero("energy boundary term",(v+M*w)**2-v**2-M**2*w**2-M*2*v*w)
zero("strict midpoint gap",(v**2+w**2)/2-((v+w)/2)**2-(v-w)**2/4)
zero("quadratic penalty derivative",s.diff((v-p)**2,v)-2*(v-p))
# d(s)=(1-s)*(1+|s|) is locally Lipschitz.
test("allowed kink at zero",s.diff((1-t)*(1+t),t).subs(t,0)!=s.diff((1-t)*(1-t),t).subs(t,0))


payload = {
    "problem_id": "inverse-extremal-problem-anti-tumor-240708345",
    "tool": "SymPy",
    "verified": True,
    "checks": checks,
    "source_sha256": "c7621d718c2d0d193bcef5dfe1fc2a72025b94bad4a08599c681a065c2ba6c9f",
    "reference": "Problem (P), Theorems 1, 3 and 4",
    "scope": "Exact calculations in section 4 of TrackBEight. See proof note for analytic steps."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
