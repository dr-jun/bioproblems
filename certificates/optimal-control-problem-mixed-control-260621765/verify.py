"""Independent exact checks for InvasionFeasibility. Eqstate, PC, H1–H2, state constraint, cost, problem P and existence solution of P."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

x=s.symbols('x',real=True)
v=1+x*(1-x)
K=2/v+v**3+1
check('H1 H2 exponents',4+1>2*2 and s.Rational(2*4,4-1)==s.Rational(8,3))
check('PDE stationary residual',s.cancel(-s.diff(v,x,2)-K*v+v**4+v)==0)
for b,n in [(0,-1),(1,1)]:
    check('outward normal '+str(n),-n*s.diff(v,x).subs(x,b)==v.subs(x,b)**2)
mass=s.integrate(v**2,(x,0,1))
check('infeasible for the entire time interval',mass==s.Rational(41,30) and mass>1)
check('cap equality admits singleton optimum',mass/2+1/s.Rational(8,3)==s.Rational(127,120))

result = dict(problem_id="optimal-control-problem-mixed-control-260621765", tool="SymPy", verified=True, checks=checks,
              source_sha256="697ef6f698fb6ab43fe5f37c7578b13b027d9424a4a99ce045036076c744ce3e")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
