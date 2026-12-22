"""Reproducible checks for PMC6882484 · Methods, Papp, microsomes and data analysis, Table 1, Figs. 1–2."""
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


z=s.Symbol("z")
J=s.integrate((1-z*z)**4,z)
zero("beta normalizer",J.subs(z,1)-Q(128,315))
def pval(F):
    return 1-J.subs(z,s.sqrt(F/(10+F)))/J.subs(z,1)
def score(delta,a,b):
    return 6*delta**2/(a*a+b*b)
for label,x,a,y,b,sig in [
        ('Tmax','1.00','0.12','1.00','0.18',False),
        ('Cmax','146.9','10.17','194.0','10.53',True),
        ('half life','10.88','4.38','13.69','4.81',False),
        ('AUC','1.31','0.29','2.23','0.53',True),
        ('MRT','9.25','1.10','11.48','1.50',True),
        ('CL/F','14.69','4.42','8.09','3.03',True)]:
    e=Q(1,10) if label=='Cmax' else Q(1,100)
    h=Q(1,200)
    x,a,y,b=map(Q,(x,a,y,b))
    diff=abs(y-x)
    low=score(max(0,diff-e),a+h,b+h)
    high=score(diff+e,a-h,b-h)
    check(label+' rounding',pval(low)<Q(1,20) if sig else pval(high)>Q(1,20),
          (str(pval(high).evalf(9)),str(pval(low).evalf(9))))
    check(label+' central',low<=score(diff,a,b)<=high,str(pval(score(diff,a,b)).evalf(10)))
zero('F ratio scenario A',Q(223,262)/Q(1,2)-Q(223,131))
zero('F ratio scenario B',Q(223,524)/Q(1,2)*2-Q(223,131))
zero('efflux ratio',Q(320,191)-Q('3.20')/Q('1.91'))
zero('unit conversion',1/(Q(1,1000))-1000)
check('declared doses',2*20==40)


payload = dict(problem_id='influence-verapamil-pharmacokinetics-o-20920191688844', source_xml_sha256='6631e396aa58946711cdf8b062beac09758df1426cf5d56e7a011bc1108d0ded',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
