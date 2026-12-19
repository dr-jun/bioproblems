"""Algebraic verification. P1 and P2, nondimensional second phase, both pattern theorems and stability appendix"""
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

q,D,r,u,v,m,h,z,d,w,l=s.symbols('q D r u v m h z d w l')
M=s.Matrix([[(-D*q-r)/h,u*q/h,0],[1/z,-(q+1)/z,0],[-d/m,0,-q/m]])
P=(D*q+r)*(1+q)-u*q
zero('modal characteristic',(l*s.eye(3)-M).det()-(l+q/m)*(l*l+l*((D*q+r)/h+(q+1)/z)+P/(h*z)))
zero('square',P.subs({D:h*h,r:v*v})-(h*q-v)**2-((h+v)**2-u)*q)
zero('constant forcing',(-d*w/m)*m+d*w)
zero('gap domain',P.subs({D:1,r:1,u:5})-q*(q-3)-1)
check('continuum band',P.subs({D:1,r:1,u:5,q:1})<0)
zero('neutral mode',P.subs({D:1,r:1,u:4,q:1}))
zero('flat reaction',P.subs(r,0)-q*(D*(q+1)-u))

out = dict(problem_id='treatment-induced-shrinking-tumour-aggregate-200712454', tool='SymPy', checks=checks, verified=True,
           source_sha256='1eef54f10b12ce92b061e5cd64ff573493d9109c06fb9b5cb51f50444621fb19', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
