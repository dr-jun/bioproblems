# arXiv:1006.5069 · System 1, Eq. 2, Table 1, bifurcation analysis lines 300–321, arXiv v1 · https://arxiv.org/abs/1006.5069
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, expected=0):
    difference = s.factor(value - expected)
    if difference != 0:
        raise AssertionError((name, difference))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,e,p,C,z,w,b,m,B,r,r1,r2,x,y=s.symbols('a e p C z w b m B r r1 r2 x y',positive=True)
g=(1-w)*(e+a*w)
check('root discriminant',4*a*(g-p*C),(a+e)**2-4*a*p*C-(2*a*w-a+e)**2)
check('missing divisor',g.subs({w:R(1,4),a:2,e:1})-9,-R(63,8))
check('fold residual',g.subs(w,(a-e)/(2*a)),(a+e)**2/(4*a))
J=s.Matrix([C-(e+a*w)*z,w*(1-w-p*z)]).jacobian([z,w])
check('positive branch determinant',J.det().subs(z,(1-w)/p),w*(e-a+2*a*w))
check('projected Hessian',s.diff(w*(1-w-(e/C)*(C/e-a*C/e**2*w)),w,2),2*(a/e-1))
check('mixed derivative',s.diff(w*(1-w-p*z),p,w).subs(z,C/e),-C/e)
check('scaling',B/r*(r1*x/b+r2*y/m),B*r1*x/(r*b)+B*r2*y/(r*m))
check('fold Hessian',s.diff(g,w,2),-2*a)

payload = dict(problem_id='role-antibodies-paradigm-mathematical-cancer-10065069', tool='SymPy', verified=True,
               source_sha256='47933ec229dc039b79f526eee3fe0bc88ae4f0ac6d4d245eef070f59df8bf3e0', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
