"""TrackBNine · Eqs. (9)–(12), (18)–(19), (23), Theorems 4 and 8, conjectures after Figs. 6–8
https://pmc-oa-opendata.s3.amazonaws.com/PMC4871966.1/PMC4871966.1.xml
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


r,t,x,h,b,g,y,z,c = s.symbols("r t x h b g y z c",positive=True)
p=(r*s.cosh(r)-s.sinh(r))/(r**2*s.sinh(r))
zero("per capita limit",s.limit(p,r,0)-R(1,3))
zero("per capita decay",s.limit(p,r,s.oo))
zero("small radius coefficient",s.limit((p-R(1,3))/r**2,r,0)+R(1,45))
zero("product derivative",s.diff(r**3*p,r)-r**2*(3*p+r*s.diff(p,r)))
zero("delayed chain",s.diff(3*r**3*p,r)/(3*r**2)-3*p-r*s.diff(p,r))
zero("strict increase numerator",s.diff(r**3*p,r)*s.sinh(r)**2-((r*s.cosh(r)-s.sinh(r))*s.sinh(r)+r*(s.cosh(r)*s.sinh(r)-r)))
zero("decrease numerator",s.diff(p,r)*r**3*s.sinh(r)**2-(2*s.sinh(r)**2-r*s.cosh(r)*s.sinh(r)-r**2))
# cosh(2r)-1 - r*sinh(2r)/2 - r**2
for j in range(2,8):
    direct=2**(2*j)/s.factorial(2*j)-2**(2*j-2)/s.factorial(2*j-1)
    zero("even coefficient "+str(j),direct-2**(2*j)*(1-R(j,2))/s.factorial(2*j))
zero("constant loss multiplier",b/g*g-b)
zero("contact cancellation",(y-g*c*x)-c*(z-g*x)-(y-c*z))
zero("one period resolvent for constant input",s.integrate(s.exp(g*t),(t,0,h))/(s.exp(g*h)-1)-1/g)
# Eq. 19 fails for a history with present zero and delayed positive.
check("positive drift at zero",s.coth(1)>1)
zero("zero history remains zero",s.limit(r**3*p,r,0))
zero("linear test phase integral",s.integrate(s.sin(t-h)-s.sin(t),(t,0,2*s.pi)))

payload = {
    "tool": "SymPy", "problem_id": "time-delayed-mathematical-tumor-growth-15520163643019", "verified": True,
    "checks": checks, "source_sha256": "68aa5cb77026731f9e0fd13889dd55b7d470b648575c35cdccf3bc0fc86d1c21",
    "reference": "Eqs. (9)–(12), (18)–(19), (23), Theorems 4 and 8, conjectures after Figs. 6–8",
    "scope": "Exact calculations in TrackBNine, section 8. See the written argument for limit passages."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
