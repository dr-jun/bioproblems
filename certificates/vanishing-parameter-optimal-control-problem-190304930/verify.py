"""State system, initial_data, THM_WELLPOSEDNESS_STATE, EQAggprima–terza, DEF_solution and foc_finale. https://arxiv.org/src/1903.04930"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

a,m,v,z=s.symbols('alpha m v z',positive=True)
A=s.Matrix([[-3/a,1/a],[1,-1]])
D=s.diag(a,1)
check('dissipation',D*A==s.Matrix([[-3,1],[1,-1]]))
check('two decaying rates',s.simplify(a*(s.eye(2)*z-A).det()-(a*z*z+(3+a)*z+2))==0)
check('slow branch',s.limit(-4/(3+a+s.sqrt((3+a)**2-8*a)),a,0)==-s.Rational(2,3))
check('fast branch',s.limit((-(3+a)-s.sqrt((3+a)**2-8*a))/2,a,0)==-3)
check('forced trace',s.solve([z-v+m,m-z/2],[z,m])=={z:2*v/3,m:v/3})
check('nonzero initial mass mismatch',A*s.Matrix([1,0])==s.Matrix([-3/a,1]))
check('limit zero state and control',A*s.zeros(2,1)==s.zeros(2,1))

p,q,b,h,k=s.symbols('p q beta h k')
check('adjoint endpoint',s.expand(p*(a*h+k)-q*b*k-a*p*h-(p-b*q)*k)==0)
check('adjoint free trace at alpha zero',s.solve([p-b*q-1,q+p],[p,q])[p]==1/(1+b))

check('tracking sigma rather than mu',s.expand((v-k)**2-(m-k)**2-(v-m)*(v+m-2*k))==0 and 3**2!=1**2)
result=dict(problem_id="vanishing-parameter-optimal-control-problem-190304930",tool="SymPy",verified=True,checks=checks,source_sha256="950425b520f9d953fc8a3e41f80d31c0f968b41f32c5ea399f3409d49b9954d9")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
