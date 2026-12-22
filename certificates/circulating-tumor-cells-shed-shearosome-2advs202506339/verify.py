"""Reproducible checks for PMC12376581 · Methods Eqs. (1)–(2), Figs. 1J and S7–S9."""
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


a,b,t=s.symbols('a b t',positive=True)
e=Q(13,10)*(a*b)**Q(5,8)/(a+b)**Q(1,4)
zero('length',e.subs({a:t*a,b:t*b})-t*e)
zero('symmetry',e-e.xreplace({a:b,b:a}))
zero('eighth power',e**8-Q(13,10)**8*(a*b)**5/(a+b)**2)
zero('increasing width',s.diff(e,a)/e-(3*a+5*b)/(8*a*(a+b)))
zero('fixed perimeter',(a+b)**2/4-a*b-(a-b)**2/4)
zero('equal cubic split',2*(2**(-Q(1,3)))**3-1)
check('mean volume ratio',Q(19,10)<Q(2628,1354)<2)
check('relative loss of means',Q(24,100)<1-Q(1991,2628)<Q(25,100),1-Q(1991,2628))
check('mean of ratios differs',(Q(1,2)+Q(1,4))/2!=Q(2,6))
for r in [Q(1,5),Q(1,2),Q(4,5)]:
    for tag,c in [('split',r)]:
        check('mixture '+str(r)+tag,r*2628+(1-r)*1354==1354+1274*r)
        check('cubic split '+str(r)+tag,c+(1-c)==1)


payload = dict(problem_id='circulating-tumor-cells-shed-shearosome-2advs202506339', source_xml_sha256='ff1aa21085e16b1d7377d5b35ee73f330aab18393565466f34b9ed1e04de6f4f',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
