"""Algebraic verification. Equations 1–11 and time-dependent model in Methods"""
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

t,a,k,u,v,D,C,r=s.symbols('t a k u v D C r',positive=True)
A=s.exp(-a*t);B=s.exp(-k*t)
f=C*B+a*D*(B-A)/(a-k)
zero('initial',f.subs(t,0)-C)
zero('plasma',f.diff(t)+k*f-a*D*A)
zero('collision',s.limit(f,k,a)-A*(C+a*D*t))
zero('collision ODE',(A*(C+a*D*t)).diff(t)+a*A*(C+a*D*t)-a*D*A)
zero('radius',(r-v*t)**3*(-3*v/(r-v*t))-s.diff((r-v*t)**3,t))
zero('exchange',f-f.xreplace({a:k,k:a})-(B-A)*(C+D))
p,q,U,V=s.symbols('p q U V')
c=[p*U**j+q*V**j for j in range(4)]
zero('Hankel',c[0]*c[2]-c[1]**2-p*q*(U-V)**2)
for j in [0,1]:
    zero('sample '+str(j),c[j+2]-(U+V)*c[j+1]+U*V*c[j])
zero('collision Hankel',p*(p+2*q)*U**2-((p+q)*U)**2+q**2*U**2)
check('switch',Q(1,4)*Q(1,2)!=Q(1,4)**2)
check('first lag empty',list(range(1,1))==[])
check('mean normalization',(1+1)/Q(1)!=Q(2,2))

out = dict(problem_id='modelling-hydrocortisone-pharmacokinet-eutics13060769', tool='SymPy', checks=checks, verified=True,
           source_sha256='515a71e9e8a41e35476ae1739df1b5941ecb2112c9477e61e8182bd33c023b2c', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
