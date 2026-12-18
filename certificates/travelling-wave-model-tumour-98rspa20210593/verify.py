"""Exact checks for §1 of TrackBEight. See the note for the analytic proof.
https://doi.org/10.1098/rspa.2021.0593 · Eq. (1.3), (2.11), (3.22), Conjecture 3.17 and Lemma 3.19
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


n, m, v, c, k, b, d = s.symbols("n m v c k b d", positive=True)
r, h = c**-2, k/c**2
V = 1 - r*n*(1-n)*(1-m)/v
M = -h*n*m*(1-m)/v
zero("P=-c v gives the original second equation", c**2*v*V-(c**2*v-n*(1-n)*(1-m)))
zero("profile M time derivative", -c*v*M-k*n*m*(1-m)/c)
zero("cross derivative V", s.diff(V, m)-r*n*(1-n)/v)
zero("cross derivative M", s.diff(M, v)-h*n*m*(1-m)/v**2)
zero("log odds derivative", M/(m*(1-m))+h*n/v)
zero("square estimate", 2*v*V-2*v+2*r*n*(1-n)*(1-m))
zero("lower barrier clearance", (V.subs(v,d*n*(1-n))-d*(1-2*n))*d -
     (d*(1+d)-r*(1-m)-2*d**2*(1-n)))
f = (1-n)*(1-m)
zero("half slope barrier", V.subs(v,n/2)-R(1,2)-(1-4*r*f)/2)
zero("product derivative", s.diff(f,n)+s.diff(f,m)*M.subs(v,n/2)-(1-m)*(-1+2*h*m*(1-n)))
t = s.symbols("t", positive=True)
zero("indicial square", t*(V.subs(v,t*n)-t)-(R(1,4)-(t-R(1,2))**2-r*f))
zero("extended range", (2*h*b-1).subs(c**2,4*(1-b))-(k*b-2*(1-b))/(2*(1-b)))
test("strict enlargement witness", 1*R(3,5)>1-R(3,5) and 1*R(3,5)<2*(1-R(3,5)))
zero("speed squared at the witness", 4*(1-R(3,5))-R(8,5))


payload = {
    "problem_id": "travelling-wave-model-tumour-98rspa20210593",
    "tool": "SymPy",
    "verified": True,
    "checks": checks,
    "source_sha256": "73e8e50e8b2c9a6c5950cdca80ead998bbd34c21c3cbe91a9e885252d2b9bb89",
    "reference": "Eq. (1.3), (2.11), (3.22), Conjecture 3.17 and Lemma 3.19",
    "scope": "Exact calculations in section 1 of TrackBEight. See proof note for analytic steps."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
