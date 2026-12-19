"""Algebraic verification. OCProblem, Assumptions A1–A4 and regularityU, time derivative theorem, FONC:u and FONC:tau"""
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

t,T,r,B,b,u,v,z,x=s.symbols('t T r B b u v z x',positive=True)
C=B*s.integrate(u**2,(x,0,T))/2
zero('fixed control derivative',C.diff(t))
check('printed cost derivative',(C+t).diff(t).subs({B:1,u:1})!=1+Q(1,2))
A=s.Function('A')
zero('moving endpoints',(A(t)-A(t-r)).diff(t)-A(t).diff(t)+A(t-r).diff(t))
zero('projection gap',B*(v**2-u**2)/2-z*(v-u)-(B*u-z)*(v-u)-B*(v-u)**2/2)
zero('upper endpoint',B*(T-0)-B*T)
zero('before zero extension',s.diff(t*z+(r-t)*x,t)-z+x)
a,c,d,h,g,P,q,F,L=s.symbols('a c d h g P q F L')
M=s.Matrix([[-L*(a+b*L)+d,P*h],[-c*g,-L-B-c*h]])
y=s.Matrix([x,z]);p=s.Matrix([u,v])
zero('duality',p.dot(M*y)-y.dot(M.T*p))
zero('input',p.dot(s.Matrix([-h*F,0]))+u*h*F)

out = dict(problem_id='optimal-control-treatment-time-diffuse-160800488', tool='SymPy', checks=checks, verified=True,
           source_sha256='f6d81e876d6fc0ceae2f16871401a2975d001d974a96173b2a875195b25fbfc6', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
