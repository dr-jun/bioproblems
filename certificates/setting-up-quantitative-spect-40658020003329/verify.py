"""Independent mathematical checks. PMC7544799, MEDIRAD Eqs. (1)–(8), Tables 4–5 and dead-time factors."""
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

x,t,v,b,r,g=s.symbols('x t v b r g',positive=True)
f=x/(1-t*x)
same('count inversion',f.subs(x,x/(1+t*x)),x)
same('derivative',s.diff(f,x),1/(1-t*x)**2)
same('inflation',s.diff(f,x)*x/f,1/(1-t*x))
R=r*(v/b)**g/(1+(v/b)**g)
same('positive slope',s.diff(R,v),g*R*(1-R/r)/v)
same('half plateau',R.subs(v,b),r/2)
for j,(p,z,h) in enumerate([(74,542,82),(73,475,88),(72,634,115),(52,1195,102),(60,1075,91)]):
    same('instrument half '+str(j),R.subs({v:Q(z,100),b:Q(z,100),r:Q(p,100),g:Q(h,100)}),Q(p,200))
A,B,y=s.symbols('A B y',positive=True)
V=A*B
same('equal-exponent gap',V/(A**2+V)-V/(B**2+V),(B-A)/(B+A))
same('extremum numerator',(A**2+y)**2*(B**2+y)**2*s.diff(y/(A**2+y)-y/(B**2+y),y),(B**2-A**2)*(A**2*B**2-y**2))

report = dict(problem_id="setting-up-quantitative-spect-40658020003329", tool="sympy-"+s.__version__, verified=True,
              source_sha256="dfaf4ad3765a5266e48ac567506fe13c874a1585c8754c46c149253143914e13", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
