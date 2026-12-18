"""TrackBNine · 3CLM0, Eqs. 1–5, 10–17, Fig. 5
https://pmc-oa-opendata.s3.amazonaws.com/PMC10552906.1/PMC10552906.1.xml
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


K,t,D,H,h,d,a,b,r,z,l = s.symbols("K t D H h d a b r z l",positive=True)
F=lambda q: (1-s.exp(-q*t))/q
E=r*t-a*H*F(h)-b*D*H*F(d+h)
zero("free evolution",s.diff(E,t)-r+a*H*s.exp(-h*t)+b*D*H*s.exp(-d*t)*s.exp(-h*t))
zero("zero decay limit",s.limit(F(h),h,0)-t)
V=K*z*s.exp(E)/(1+z*s.exp(E))
zero("logistic derivative",s.cancel(s.diff(V,t)-s.diff(E,t)*V*(1-V/K)))
zero("initial condition",V.subs(t,0)-K*z/(1+z))
zero("logit slope bound gap",K/4-K*z/(1+z)**2-K*(z-1)**2/(4*(1+z)**2))
zero("pre post penalty ratio",s.exp(-l*(D+d))/s.exp(-l*D)-s.exp(-l*d))
check("daily effort ranking",2*R(3,5)>1 and 2*R(3,5)**2<1)
check("same total unequal cost", R(1,2)*2==1 and 2*R(1,2)**2<1)
zero("BIC logarithm at scalar likelihood",s.log(s.exp(-a))+a)

payload = {
    "tool": "SymPy", "problem_id": "optimizing-combination-therapy-murine-pmid37800167", "verified": True,
    "checks": checks, "source_sha256": "57d6d7a726d6d77b09de793825b50dbf7db01a629a1a6301d5e3898c6cdf899d",
    "reference": "3CLM0, Eqs. 1–5, 10–17, Fig. 5",
    "scope": "Exact calculations in TrackBNine, section 5. See the written argument for limit passages."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
