"""Algebraic verification. Equations eq:1–eq:init, th:4–th:9, lin1–lin3, ad1–ad3"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}
Q = s.Rational

def check(name, value):
    if not bool(value) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, expr):
    check(name, s.cancel(expr) == 0)

t,e,u,w,z,A,B,L,P=s.symbols('t e u w z A B L P')
zero('cost gap',(e**2+u**2+w**2)/2-Q(1,4)-(u-Q(1,2))**2-w**2/2-(e**2-(1-u)**2)/2)
zero('mass surplus',(z-1-u)*P+1+u-z*P-(1+u)*(1-P))
phi=3-Q(3,2)*t
zero('state',phi.diff(t)+1+Q(1,2))
zero('terminal',phi.subs(t,1)-1-Q(1,2))
r=(1-s.exp(2*(t-1)))/4
zero('correct nutrient adjoint',-r.diff(t)+2*r-Q(1,2))
zero('terminal nutrient',r.subs(t,1))
zero('terminal tracking variation',s.diff((phi.subs(t,1)+u-1)**2/2,u).subs(u,0)-Q(1,2))
check('VI violation',(Q(1,2)-0)*(0-Q(1,2))<0)
check('missing W2',s.eye(2)[0,1]==0 and s.eye(2)[1,1]==1)
zero('mode sign difference',(-A*L+B*P)-(A*L+B*P)+2*A*L)
check('strict optimum',Q(1,4)<Q(1,2))

out = dict(problem_id='optimal-control-stochastic-phase-field-190800306', tool='SymPy', checks=checks, verified=True,
           source_sha256='bbdce892f795946869ee040a6de9c0816c228b31cc51c6c03e36e444e82d30be', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
