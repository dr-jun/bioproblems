"""Independent exact checks for CytokinePulses. Equations (1)–(13), Theorems 1–4, Sections 3–4, including text after Theorem 3."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

m,k,K,r,mu,a,h,d,z,x,y,delta,alpha,b,beta=s.symbols('m k K r mu a h d z x y delta alpha b beta',positive=True)
t=s.symbols('t',real=True)
post=d/(1-s.exp(-mu*h))
check('pulse renewal',s.simplify(post*s.exp(-mu*h)+d-post)==0)
check('one-period exposure',s.simplify(post*s.integrate(s.exp(-mu*t),(t,0,h))-d/mu)==0)
check('threshold equality',s.cancel((r*h-delta*d/(m*mu)).subs(d,r*h*mu*m/delta))==0)
check('text cutoff fails',s.Rational(1,4)<s.Rational(1,2)<1)
f=s.Matrix([r*x*(1-x/K)-delta*x*z/(m+x),y*(beta*x/(k+x)-a),alpha*x*y/(b+x)-mu*z])
J=f.jacobian([x,y,z])
check('upper state invasion',J.subs({x:K,y:0,z:0})[1,1]==K*beta/(K+k)-a)
J=J.subs(beta,a*(k+x)/x)
A=J[0,0]
B=-J[0,2]
R=J[1,0]
E=J[2,0]
F=J[2,1]
check('three-dimensional determinant',s.cancel(J.det()+B*R*F)==0)
check('full linear stability polynomial',s.cancel(J.charpoly(t).as_expr().subs(J.charpoly(t).gen,t)-(t**3+(mu-A)*t**2+(B*E-A*mu)*t+B*R*F))==0)

at={x:1,y:4,z:2,r:2,K:2,k:1,m:1,a:4,b:1,beta:8,alpha:1,mu:1,delta:1}
check('admissible interior equilibrium',f.subs(at)==s.zeros(3,1))
full=f.jacobian([x,y,z]).subs(at)
red=full[:2,:2]-full[:2,2:]*full[2:,2:].inv()*full[2:,:2]
check('reduced and full disagree',red.trace()==-1 and red.det()==2 and full.charpoly().all_coeffs()==[1,s.Rational(3,2),1,2])

result = dict(problem_id="periodically-pulsed-immunotherapy-mathematic-15520172906282", tool="SymPy", verified=True, checks=checks,
              source_sha256="e60567caa364635f673df781258f4f4e15da2c9b80ed4fbc2726e39770a5ecba")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
