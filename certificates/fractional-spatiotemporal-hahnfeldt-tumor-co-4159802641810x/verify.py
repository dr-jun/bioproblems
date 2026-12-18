"""TrackBNine · Eq. 8, Thms 3.1–3.2, Algorithm 1 and Thms 4.1–4.3
https://pmc-oa-opendata.s3.amazonaws.com/PMC13087137.1/PMC13087137.1.xml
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


t,h = s.symbols("t h", positive=True)
V = s.exp(t)
K = 2*V
zero("tumour equation at alpha one", s.diff(V,t)-2/s.log(2)*V*s.log(K/V)+V)
zero("vascular equation", s.diff(K,t)-4*V+K)
zero("ray data", (K-V).subs(t,0)-1)
check("unbounded on ray", s.limit(V,t,s.oo)==s.oo)
l,d,r = s.symbols("lambda d r", positive=True)
g = l*s.log(r)-d
b = r*l*s.log(r)
zero("ray eigencondition", b-r*d-r*g)
zero("critical ratio", g.subs(r,s.exp(d/l)))
zero("critical supply", b.subs(r,s.exp(d/l))-d*s.exp(d/l))
j = s.symbols("j",integer=True)
zero("printed alpha one weights", (j+1)**2-2*j**2+(j-1)**2-2)
zero("literal corrector first step constant forcing", 1+h*(2+2)/2-(1+h)-h)
check("half order printed endpoint is nonreal", s.im(s.Integer(-1)**R(3,2)) != 0)
z = -R(1,100)+s.I*R(9,10)
check("test point inside stated region", s.re(z)<0 and s.expand(z*s.conjugate(z))<1)
def gain(a):
    return s.expand(a*s.conjugate(a))
check("trapezoidal PECE test point unstable", gain(1+z+z*z/2)>1)
zero("repaired first step sqrt forcing defect", h*s.sqrt(h)/2-s.integrate(s.sqrt(t),(t,0,h))+h**R(3,2)/6)

payload = {
    "tool": "SymPy", "problem_id": "fractional-spatiotemporal-hahnfeldt-tumor-co-4159802641810x", "verified": True,
    "checks": checks, "source_sha256": "14497cb6c67f2ed61d09a8b352b3c693c837db0d05fba23484bf8ab6bfb6dda1",
    "reference": "Eq. 8, Thms 3.1–3.2, Algorithm 1 and Thms 4.1–4.3",
    "scope": "Exact calculations in TrackBNine, section 1. See the written argument for limit passages."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
