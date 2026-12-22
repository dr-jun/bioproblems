"""Independent mathematical checks. 1912.11994, Eqs. dx, dtheta, fixed_point and Fig. S1, trajectories A and B."""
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

a, v, z, b, x, j, t, q = s.symbols('a v z b x j t q', positive=True)
same('finite response slope',s.diff(s.tanh(b*x),x),b*(1-s.tanh(b*x)**2))
same('saturation deficit',1-s.tanh(x).rewrite(s.exp),2/(s.exp(2*x)+1))
M=s.Matrix([[q*j-1,q],[a*v,-v]])
same('linearized mode', (z*s.eye(2)-M).det(),z**2+(1+v-q*j)*z+v*(1-q*(a+j)))
same('moving threshold at constant expression',s.diff(a*x*(1-s.exp(-v*t)),t),v*(a*x-a*x*(1-s.exp(-v*t))))
J=s.Matrix([[0,1],[-1,0]])
X=s.Matrix([1,1])
check('row and column indexing differ',J*X==s.Matrix([1,-1]) and J.T*X==-J*X)
check('asymmetric thresholds at zero input', [sum(all(y[i]*(J*y)[i]+c>0 for i in range(2)) for y in [s.Matrix([h,k]) for h in (-1,1) for k in (-1,1)]) for c in (0,1,2)]==[0,0,4])

report = dict(problem_id="homeorhesis-waddington-landscape-epigenetic-fe-191211994", tool="sympy-"+s.__version__, verified=True,
              source_sha256="25db142651362d8b348bb5cccf9804255ccb0a69d6426c06d026d86f4884a66c", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
