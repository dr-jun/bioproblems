"""Independent mathematical checks. PMC11919270, Eqs. (1)–(2), Table 3 and supporting model PSP4-14-435-s001, LONGITUDINAL."""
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

a,b,c,d,e,f,D,V,x=s.symbols('a b c d e f D V x',positive=True)
M=s.Matrix([[-a,0,0,0,0],[a,-b,0,0,0],[0,b,-c,0,0],[0,0,c,-d-f,e],[0,0,0,d,-e]])
start=s.Matrix([D,0,0,0,0])
I=s.eye(5)
for j,m in enumerate([0,0,0,-f,0]):same('balance '+str(j),sum(M[:,j]),m)
same('poles',(x*I-M).det(),(x+a)*(x+b)*(x+c)*(x*x+(d+e+f)*x+e*f))
H=((x*I-M).inv()*start)[3]/V
same('area',H.subs(x,0),D/(V*f))
same('mean transit time',-s.diff(H,x).subs(x,0)/H.subs(x,0),1/a+1/b+1/c+(1+d/e)/f)
same('nonidentifiability',H,H.xreplace({a:c,c:a}))
same('terminal discriminant',(d+e+f)**2-4*e*f,(e-f)**2+d*(d+2*e+2*f))
same('equal rates',H.subs({a:1,b:1,c:1}),D*(x+e)/(V*(x+1)**3*(x*x+(d+e+f)*x+e*f)))
check('impossible printed range',608>350)
check('median outside either ordering',1794>max(608,350))

report = dict(problem_id="intranasal-diamorphine-population-phar-01002psp413186", tool="sympy-"+s.__version__, verified=True,
              source_sha256="8ef39ca594f9c7e626b94955aed50ab4f95e175da95b5d325cad0b2baabe4a53", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
