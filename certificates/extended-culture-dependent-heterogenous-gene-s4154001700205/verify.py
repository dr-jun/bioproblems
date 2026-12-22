"""Reproducible checks for PMC5543144 · Fig. 1 and Figs. 2–5, Supplementary information pp. 1–2."""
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


x,k,a,b,d,r,l,y,z=s.symbols('x k a b d r l y z',positive=True)
f=b+a*x**2/(k+x**2)-d*x
P=d*x**3-(a+b)*x**2+d*k*x-b*k
zero('stationary polynomial',f*(k+x**2)+P)
zero('no negative roots',-P.subs(x,-x)-(d*x**3+(a+b)*x**2+d*k*x+b*k))
zero('zero basal branch',P.subs(b,0)-x*(d*x**2-a*x+d*k))
zero('zero basal discriminant',s.discriminant(d*x**2-a*x+d*k,x)-a**2+4*d*d*k)
zero('three simple roots',P.subs({d:1,k:11,b:Q(6,11),a:Q(60,11)})-(x-1)*(x-2)*(x-3))
zero('triple root',P.subs({d:1,k:3,b:Q(1,3),a:Q(8,3)})-(x-1)**3)
zero('cofactor derivative',s.diff(f,k)+a*x**2/(k+x**2)**2)
zero('Hill maximum slope',s.diff(f,x,2)-2*a*k*(k-3*x**2)/(k+x**2)**3)
zero('inhibition difference',a*k/(k+x)-a*k/(k+y)-a*k*(y-x)/((k+x)*(k+y)))
zero('Tcf3 equilibrium', (r-l*(1+a*y/(k+y))*z).subs(z,r*(k+y)/(l*(k+y+a*y))))
zero('B equilibrium',(r-l*a*k*y/(k+x)).subs(y,r*(k+x)/(l*a*k)))


payload = dict(problem_id='extended-culture-dependent-heterogenous-gene-s4154001700205', source_xml_sha256='f9ffba0b180f0136c11af3a6fd660697a937fae79c644b4994f8e447ca2aefa0',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
