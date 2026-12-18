"""TrackBNine · Eqs. 4–8, Table 1 and Figs. 2–4
https://pmc-oa-opendata.s3.amazonaws.com/PMC12364355.1/PMC12364355.1.xml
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


a,p,n,r,sn,m,j,d,e,b,u,x,y,z,l,h,q = s.symbols("A P N r s m j d e b u x y z l h q", positive=True)
ap,mp,mn,mu,k,c = s.symbols("ap mp mn mu k c",positive=True)
G=1-a-p-n
fa=b+j*a*G-m*a-mu*u*a
fp=r*p*G-d*p+e*n-l*u*p-mp*p-k*u*p-c*p/(h+p+n)
fn=sn*n*G+d*p-e*n+l*u*p-mn*n-c*n/(h+p+n)
zero("resistance cancels directly",fp+fn-((r*p+sn*n)*G-mp*p-mn*n-k*u*p-c*(p+n)/(h+p+n)))
H=x*fa+y*fp+z*fn
B=mu*a*x+k*p*y+l*p*(y-z)
zero("full switch",s.diff(H,u)+B)
zero("linear switching",s.diff(H+p+n+u,u)-1+B)
zero("quadratic stationarity",s.diff(H+(p+n)**2+u**2,u).subs(u,B/2))
zero("quadratic gap",u**2-B*u-(u-B/2)**2+B**2/4)
zero("off target variation",s.diff(H,mu)+x*a*u)
zero("induced variation",s.diff(H,l)-u*p*(z-y))
zero("spontaneous loss",s.diff(H,d)-p*(z-y))
zero("regain",s.diff(H,e)-n*(y-z))
zero("Null N invariant",fn.subs({n:0,d:0,l:0}))
zero("short time control slope",B.subs({x:0,y:2*(p+n),z:2*(p+n)})/2-k*p*(p+n))

payload = {
    "tool": "SymPy", "problem_id": "optimal-control-multiple-myeloma-assuming-nalpcbi1012225", "verified": True,
    "checks": checks, "source_sha256": "73930c9351d2c773706dddb9e65db0d606b57f6a1a778d25003b001cc53cc057",
    "reference": "Eqs. 4–8, Table 1 and Figs. 2–4",
    "scope": "Exact calculations in TrackBNine, section 6. See the written argument for limit passages."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
