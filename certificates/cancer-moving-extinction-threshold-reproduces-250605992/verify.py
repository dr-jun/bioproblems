"""Exact checks for §6 of TrackBEight. See the note for the analytic proof.
https://arxiv.org/abs/2506.05992 · Model 2, daily development function and supplement §1.3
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


x,r,m,n,Z,loss=s.symbols("x r m n Z loss", positive=True)
G=n*x*(r-m*x**(1/n))
zero("growth slope",s.diff(G,x)-n*r+(n+1)*m*x**(1/n))
zero("curvature",s.diff(G,x,2)+m*(n+1)/n*x**(1/n-1))
zero("slope convexity transition",s.diff(G,x,3)-m*(n+1)*(n-1)/n**2*x**(1/n-2))
p=n*r/((n+1)*m)
zero("peak value",n*p**n*(r-m*p)-m*p**(n+1))
zero("critical slope",n*r-(n+1)*m*p)
zero("implicit root motion",s.diff(G-loss,loss)+1)
H=x*(1-x)
test("double root at fold",s.factor(H-R(1,4))==-(2*x-1)**2/4)
zero("first day", (x+H-R(1,8)).subs(x,R(1,4))-R(5,16))
zero("second day", (x+H-R(15,64)).subs(x,R(5,16))-R(75,256))
zero("new threshold", H.subs(x,R(3,8))-R(15,64))
test("reversal before fold",R(75,256)<R(5,16)<R(3,8)<R(1,2))
zero("correct time change", (G-loss)/(n*r)-(x-m/r*x**(1+1/n)-loss/(n*r)))
test("inverse time counterexample", R(3)/(1/R(2))!=R(3,2))


payload = {
    "problem_id": "cancer-moving-extinction-threshold-reproduces-250605992",
    "tool": "SymPy",
    "verified": True,
    "checks": checks,
    "source_sha256": "c59ec85b9c6d8e6b1e7d3cd01d350aff34d028ec13fed3ceb06576600ff2ee2a",
    "reference": "Model 2, daily development function and supplement §1.3",
    "scope": "Exact calculations in section 6 of TrackBEight. See proof note for analytic steps."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
