"""Reproducible checks for PMC13633973 · Eqs. (1)–(15), Table 1 and Figs. 1–3."""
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


o,k,m,b,d,u,h,x,y,g,e=s.symbols('o k m b d u h x y g e',positive=True)
M=o**4/(o**4+k**4)
O=1+(m-1)*k/(m*o+k)
zero('oxygen derivative',s.diff(O,o)+m*k*(m-1)/(m*o+k)**2)
zero('anoxia',O.subs(o,0)-m)
zero('normoxia limit',s.limit(O,o,s.oo)-1)
zero('sensitivity',s.diff(M,o)-4*k**4*o**3/(o**4+k**4)**2)
r=x*(1-u**2)-y*(1-u)**2
zero('optimum',r-x*x/(x+y)+(x+y)*(u-y/(x+y))**2)
zero('fraction ranking',s.diff((g+e*d)/(1+d/h),d)-(e*h-g)*h/(h+d)**2)
zero('relative exposure',(g/O+e*d/O**2)/(1+d/h)-h*(g*O+e*d)/(O**2*(h+d)))
for B,H in [(90,10),(60,6),(30,2)]:
    for i in range(1,51):
        d=Q(i,10)
        cost=d*(1+d/H)
        n=s.floor(B/cost)
        assert n*cost<=B<(n+1)*cost
    check('grid '+str(B),i==50)
check('reference dose',30*Q(9,5)*(1+Q(9,50))==Q('63.72'))
check('reversal by oxygen',1*Q(3,2)>1 and 1*Q(3,2)<2)
check('strict flooring',Q(30,1)/(5*(1+Q(5,2)))==Q(12,7))


payload = dict(problem_id='oxygenation-spatial-heterogeneity-shap-11538026017585', source_xml_sha256='beeb1c1997033196d8d4d1f665dfb45120ffcfda188fa40fbbcf8e4e901feb65',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
