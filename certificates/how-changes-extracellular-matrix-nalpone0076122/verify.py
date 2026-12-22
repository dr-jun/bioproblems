"""Independent mathematical checks. PMC3789713, Model description, growth and apoptosis probabilities, e001–e004."""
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

x,r,t,h,b=s.symbols('x r t h b',real=True)
f=lambda z:(1+z/s.sqrt(1+z**2))/2
same('midpoint',f(0),Q(1,2))
same('opposite tails',f(x)+f(-x),1)
same('positive response',s.diff(f(x),x),1/(2*(1+x**2)**Q(3,2)))
same('curvature',s.diff(f(x),x,2),-3*x/(2*(1+x**2)**Q(5,2)))
same('apoptosis',1-b*(1-(1-f(x))),1-b*f(x))
same('matched sum',b*f(x)+(1-b*f(x)),1)
same('offset competition',r*f(x)-b*f(t),(1-b*f(t))+r*f(x)-1)
same('symmetric noise',(f(h)+f(-h))/2,Q(1,2))
check('positive mean attenuation',(f(3)+f(1))/2<f(2))
check('negative mean enhancement',(f(-3)+f(-1))/2>f(-2))

report = dict(problem_id="how-changes-extracellular-matrix-nalpone0076122", tool="sympy-"+s.__version__, verified=True,
              source_sha256="835c56551c395da7de799fd8ece1eafcb2807a9881fe31ce9cc3e7b93810fc2a", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
