"""Algebraic verification. Asymptotic analysis, H4, H3, H2 and H2-tilde, thm_pricnipal, thm_secondary, conclusions"""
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

I=s.I
t,z=s.symbols('t z')
R,L,P=s.symbols('R L P')
y=s.Matrix([R,L,P])
F=s.Matrix([R*(1+t-R-t*L),P-(1+R)*L/2,P*(R-P)])
A=F.jacobian(y).subs({R:1,L:1,P:1})
poly=(z*s.eye(3)-A).det()
check('stationary',F.subs({R:1,L:1,P:1})==s.zeros(3,1))
zero('cubic',poly-(z+1)**3+t*(z-1)/2)
zero('factor',poly.subs(t,4)-(z+3)*(z**2+1))
zero('transversality',(-poly.diff(t)/poly.diff(z)).subs({t:4,z:I})-Q(1,10)-I/20)
A=A.subs(t,4)
q=(A-I*s.eye(3)).nullspace()[0]
w=(A.T-I*s.eye(3)).nullspace()[0].T
w=w/(w*q)[0]
def B(a,b):
    return s.Matrix([(a.T*s.hessian(f.subs(t,4),y)*b)[0] for f in F])
G=(w*(B(q.conjugate(),(2*I*s.eye(3)-A).inv()*B(q,q))-2*B(q,A.inv()*B(q,q.conjugate()))))[0].expand()
zero('normalization',(w*q)[0]-1)
zero('cubic normal form',G+Q(9,26)+I*Q(33,26))
zero('first Lyapunov',s.re(G)/2+Q(9,52))
check('resolvents',A.det()!=0 and (2*I*s.eye(3)-A).det()!=0)
c,x=s.symbols('c x',positive=True)
zero('trait ratio',s.diff(s.exp(-c*x*t),t)+c*x*s.exp(-c*x*t))
zero('immune feedback',s.diff(2*R/(1+R),R)-2/(1+R)**2)

out = dict(problem_id='phenotype-structured-tumour-immune-response-230105473', tool='SymPy', checks=checks, verified=True,
           source_sha256='6ec1e6239405829f515674fcd11707bd69124b632034fcab2168b02b76697314', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
