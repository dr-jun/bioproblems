"""Independent mathematical checks. PMC13669425, Eqs. (1)–(4), daily anatomy, 22 patients and 299 fractions, Fig. 3."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

a,b,l,h,x,y,r=s.symbols('a b l h x y r',positive=True)
f=lambda k,d:k*d*(3+k*d)
same('pair swap',f(a,h)+f(b,l)-f(b,h)-f(a,l),(a-b)*(h-l)*(3+(a+b)*(h+l)))
same('target increase per pair',f(1,x-y)+f(1,x+y)-2*f(1,x),2*y**2)
same('constant anatomy ratio gap',f(a,x)*(f(1,x+y)+f(1,x-y))-f(1,x)*(f(a,x-y)+f(a,x+y)),6*a*x*y**2*(1-a))
same('variance update',x**2+y**2-2*((x+y)/2)**2,(x-y)**2/2)
same('two-point standard deviation',((a-(a+b)/2)**2+(b-(a+b)/2)**2)/2,(a-b)**2/4)
def ratio(k,d):
    return sum(f(i,j) for i,j in zip(k,d))/sum(f(1,j) for j in d)
k=[Q(1,5),Q(4,5)]
d=[Q(3,2),Q(9,2)]
check('actual ordering can hurt',ratio(k,d)>ratio(k,[3,3])>ratio(k,d[::-1]))
check('MHRT sum',sum(d)*10==60)
check('SBRT sum',2*(Q('3.63')+Q('10.87'))+Q('7.25')==Q('36.25'))
same('rounding of symmetric shifts',Q('10.87')-Q('7.25'),Q('7.25')-Q('3.63'))

report = dict(problem_id="evaluation-online-dose-guided-01002acm270865", tool="sympy-"+s.__version__, verified=True,
              source_sha256="86f00f411bb7c159ae271acc032d1ae22a553240f1ffb24d124c45e1216b1731", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
