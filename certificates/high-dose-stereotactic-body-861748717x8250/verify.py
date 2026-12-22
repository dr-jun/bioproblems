"""Reproducible checks for PMC4231524 · TCP model M1, Fig. 4a–c, LC and OS analyses."""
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


D,m,g=s.symbols('D m g',positive=True)
for name,e,expected in [('printed',4/g,1/g),('slope',4*g,g)]:
    F=1/(1+(m/D)**e)
    zero(name+' midpoint',F.subs(D,m)-Q(1,2))
    zero(name+' normalized slope',(m*s.diff(F,D)).subs(D,m)-expected)
    for num,lo,hi in [(4,4635,4645),(9,5475,5485)]:
        # Integer powers compare the algebraic inverse with both rounding endpoints.
        power=e.subs(g,Q(122,100))
        p,q=power.as_numer_denom()
        val=num**q
        inside=Q(lo,3490)**p <= val < Q(hi,3490)**p
        check(name+' odds '+str(num),bool(inside)==(name=='slope' and num==4),s.N(Q(349,10)*num**(1/power),9))
        if name=='slope':
            check(f'rounding witness 34.91 odds {num}',Q(lo,3491)**p <= val < Q(hi,3491)**p)
        else:
            check(f'exclude entire printed rounding box {num}',num**243 > Q(hi,3485)**800)
zero('positive derivative',s.diff(1/(1+(m/D)**g),D)-g*(m/D)**g/(D*(1+(m/D)**g)**2))
check('cohorts',83+12==95)


payload = dict(problem_id='high-dose-stereotactic-body-861748717x8250', source_xml_sha256='d29fca4c8fc4dc38ec96cad19401f3d0766ce558f25200cb12e66c98adc0c793',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
