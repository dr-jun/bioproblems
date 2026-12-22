"""Independent mathematical checks. PMC13036952, Eqs. (1)–(3), (6)–(13), Fig. 4, plastic phenotype switching."""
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

a,b,c,k,h,x,y,z,t=s.symbols('a b c k h x y z t',positive=True)
A=s.Matrix([[-k,k,0],[a*k/b,-a*k/b-h,h],[0,b*h/c,-b*h/c]])
check('row sums',A*s.ones(3,1)==s.zeros(3,1))
check('detailed balance',s.simplify(s.diag(a,b,c)*A-A.T*s.diag(a,b,c))==s.zeros(3))
check('stationary',s.simplify(s.Matrix([[a,b,c]])*A)==s.zeros(1,3))
v=s.Matrix([x,y,z])
same('Dirichlet form',-(v.T*s.diag(a,b,c)*A*v)[0],a*k*(x-y)**2+b*h*(y-z)**2)
S=k*(1+a/b)+h*(1+b/c)
P=k*h*(a+b+c)/c
same('nonzero modes',(t*s.eye(3)-A).det(),t*(t*t+S*t+P))
same('discriminant',S**2-4*P,(k*(1+a/b)-h*(1+b/c))**2+4*k*h*a/b)
check('one absent edge',A.subs(k,0).rank()==1 and A.subs(h,0).rank()==1)
same('binary relaxation',s.diff(b/(a+b)+(x-b/(a+b))*s.exp(-k*(a+b)*t/b),t),k-k*(a+b)/b*(b/(a+b)+(x-b/(a+b))*s.exp(-k*(a+b)*t/b)))
same('same-cell covariance term',x*k*h+(1-x)*y*z-(x*k+(1-x)*y)*(x*h+(1-x)*z),x*(1-x)*(k-y)*(h-z))

report = dict(problem_id="regulatory-network-spatial-reveal-cooperativ-12885026156912", tool="sympy-"+s.__version__, verified=True,
              source_sha256="539d36ad0c3b8391e597c25f36b918e4c5a60e53793e9420933e1f08b6a55d18", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
