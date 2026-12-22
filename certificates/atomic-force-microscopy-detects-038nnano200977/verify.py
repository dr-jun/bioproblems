"""Independent mathematical checks. PMC3079421, AFM model (1)–(2), Figs. 2c, 4 and 5."""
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

a,b,x,y=s.symbols('a b x y',positive=True)
f=[a*x**j+b*y**j for j in range(5)]
D=f[0]*f[2]-f[1]**2
same('Hankel determinant',D,a*b*(x-y)**2)
same('root sum',f[0]*f[3]-f[1]*f[2],(x+y)*D)
same('root product',f[1]*f[3]-f[2]**2,x*y*D)
same('one-rate collapse',D.subs(y,x),0)
same('rank constraint',s.Matrix(3,3,lambda i,j:f[i+j]).det(),0)
for j in range(3):
    same('annihilating recurrence '+str(j),f[j+2],(x+y)*f[j+1]-x*y*f[j])
t,u,v=s.symbols('t u v',positive=True)
g=a*s.exp(-u*t)+b*s.exp(-v*t)
same('curvature',g*s.diff(g,t,2)-s.diff(g,t)**2,a*b*(u-v)**2*s.exp(-(u+v)*t))
same('shared interval for factor five',Q(8,10)-5*Q(1,10),Q(3,10))

report = dict(problem_id="atomic-force-microscopy-detects-038nnano200977", tool="sympy-"+s.__version__, verified=True,
              source_sha256="0faa1bc3ddaaf80b6d81ebe6a49afb972f19da09e6371b964b496f9d3f04f74b", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
