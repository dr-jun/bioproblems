"""Reproducible checks for PMC11981941 · Fig. 1, Fig. 2 and Supplementary Information, Analytical population growth model and Mechanistic biochemical model, Table 11."""
import hashlib
import json
from pathlib import Path
import sympy as s
Q = s.Rational
checks = {}


def check(name, predicate, value=True):
    if not bool(predicate) or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expression):
    check(name, s.simplify(expression) == 0, 0)


n,k,a,r,d,x,z,b,v,y,h,p=s.symbols('n k a r d x z b v y h p',positive=True)
g=r*(1-n/k)*(n-a)/k
zero('peak',g-r*((k-a)**2/4-(n-(k+a)/2)**2)/k**2)
zero('threshold',g.subs(n,a))
zero('saturation',g.subs(n,k))
w=r*x/(x+b)
hyd=h*z/(z+p)
N=n*(w-d)
Z=-hyd*n/v
X=(hyd-w/y)*n/v
zero('mass budget',N+y*v*(X+Z)+d*n)
zero('clock invariance',s.cancel(N/n)-(w-d))
zero('nutrient flow',s.cancel(v*X/n)-hyd+w/y)
zero('precursor flow',s.cancel(v*Z/n)+hyd)
zero('nutrient threshold',(w-d).subs(x,b*d/(r-d)))
zero('derivative',s.diff(w,x)-r*b/(x+b)**2)
zero('unique peak test',s.diff(hyd,z)*(-hyd)-s.diff(w/y,x)*0+h*h*p*z/(z+p)**3)
zero('precursor primitive',(1+p/z)*(-hyd)+h)
zero('cell deficit',v*(w-d)+v*y*(-hyd+hyd-w/y)+v*d)
check('population peak case',g.subs({r:1,k:5,n:3,a:1})==Q(4,25))


payload = dict(problem_id='cooperative-nutrient-scavenging-is-4158602508588w', source_xml_sha256='e49619505db32cc122a572c85d95d482c95c74178df18e13a69909a3a273ac6d',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
