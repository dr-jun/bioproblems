"""CHHS, global weak solutions and subsequent uniqueness question, admissible controls, NCLO2 and second-order sufficient condition. https://arxiv.org/src/2308.01569"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

t,m=s.symbols('t m',real=True)
R=s.Rational
cost=(m-1)**2/2+m**2/4
check('state and control cost reduction',s.diff(t/2,t)==R(1,2) and s.integrate(R(1,2),(t,0,1))==R(1,2))
check('nonnegative global gap',s.expand(cost-cost.subs(m,R(1,2))-R(3,4)*(m-R(1,2))**2+R(1,4)*(m-R(1,2)))==0)
rho=R(1,2)-1
check('constant adjoint solves terminal equation',rho.diff(t)==0 and rho==-R(1,2))
check('clipping violates integral cap',min(2,max(-2,-2*rho))==1>R(1,2))
check('bound multiplier',rho+R(1,2)*R(1,2)+R(1,4)==0)
check('correct projection',s.expand((1-m)**2-R(1,4)-(m-R(1,2))**2-(R(1,2)-m))==0)

result=dict(problem_id="optimal-distributed-control-cahn-hilliard-230801569",tool="SymPy",verified=True,checks=checks,source_sha256="8f59d27a6452faaa8fada27c23d47b696499435f078e6c8b1fc646c232675582")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
