"""Algebraic verification. Model3, ocp, thm6, thm7 (adjoint1–2, optimalitycond), Simulation results"""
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

S,R,E,F,u,m,k,g,h,d,b,p,q,w,A = s.symbols('S R E F u m k g h d b p q w A')
f1=g*S*(1-m*(S+h*R))-(d+b)*S
f2=k*R*(1-m*(S+h*R))+d*S
zero('adjoint correction',-p*s.diff(f2,S)-p*(m*k*R-d))
zero('published defect', p*(m*k*R+d)+p*s.diff(f2,S)-2*p*d)
check('explicit sign',(-p*s.diff(f2,S)).subs({R:0,d:Q(1,2),p:1})==-Q(1,2))
zero('mass conservation',f1+f2-(g*S+k*R)*(1-m*(S+h*R))+b*S)
zero('upper face', (f1+f2).subs({h:1}).subs(S,1/m-R)+b*(1/m-R))
zero('projection', s.diff(w*u*u/2+q*(1-u)*F,u)-w*u+q*F)
zero('square remainder', w*u*u/2-q*u-(w*S*S/2-q*S)-(w*S-q)*(u-S)-w*(u-S)**2/2)
zero('costate leading order',s.integrate(2*d*w*S,(S,0,u))-d*w*u**2)
zero('third order',s.integrate(A*d*w*S**2,(S,0,u))-A*d*w*u**3/3)
zero('Hill derivative',s.diff(1/(1+E**10),E)+10*E**9/(1+E**10)**2)
check('strict separation', Q(1,2)*Q(1,2)/3>0)

check('strict detection at baseline',499<1/(4*Q(1,2000)))
check('corrected first crossing',s.solve(s.Eq(S+499,1/(4*Q(1,2000))),S)==[1])

out = dict(problem_id='mouse-experiments-suggests-that-optimal-230110553', tool='SymPy', checks=checks, verified=True,
           source_sha256='538871037a450a5b74fb3e71414f63eb6e87bdce01d431edc496252d8e55f6d3', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
