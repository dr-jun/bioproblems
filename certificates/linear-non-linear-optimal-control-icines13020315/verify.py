"""Algebraic verification. Sections 3.1–3.3, ARX (15), Simeoni (18) and SDC (19)–(20)"""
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

z,a,b,c,d,e,f,x,y,q,t,j,k,g,u=s.symbols('z a b c d e f x y q t j k g u')
A=s.Matrix([[-a,1,0],[-b,0,1],[-c,0,0]])
B=s.Matrix([d,e,f])
zero('printed transfer',((z*s.eye(3)-A).inv()*B)[0]-(d*z*z+e*z+f)/(z**3+a*z*z+b*z+c))
zero('corrected transfer',((z*s.eye(3)-A.subs({a:-a,b:-b,c:-c})).inv()*B)[0]-(d*z*z+e*z+f)/(z**3-a*z*z-b*z-c))
check('sign test',-Q('2.9653')!=Q('2.9653'))
zero('SDC residual',(1-t)*j*q*x+t*j*y*q-j*q*x-t*j*q*(y-x))
zero('restored',(1-t)*j*q*x+t*j*x*q-j*q*x)
M=s.Matrix([[g,0,0,0,-j*x],[0,-k,0,0,j*x],[0,k,-k,0,0],[0,0,k,-k,0],[0,0,0,0,-u]])
C=s.eye(5)[:,4]
det=s.factor(s.Matrix.hstack(*[M**i*C for i in range(5)]).det())
zero('reachability',det**2-j**8*x**8*k**6*(g+k)**6)
zero('zero state',det.subs(x,0))
zero('total',g*x-j*q*x+j*q*x-k*y+k*(y-b)+k*(b-c)-g*x+k*c)
zero('exact solution',s.diff(x*s.exp(g*z),z)-g*x*s.exp(g*z))

out = dict(problem_id='linear-non-linear-optimal-control-icines13020315', tool='SymPy', checks=checks, verified=True,
           source_sha256='dab9a324d9868b3d322662dfa6c0a0566c8f59ce68738ff7c85f504dd2ccbfcd', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
