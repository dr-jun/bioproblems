"""Algebraic verification. eq:growth through eq:log, eq:chemo-lambda, eq:rad-lambda and schedules"""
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

x,y,a,b,c,k,r,K,V,e,C,R,Y,u,w,d=s.symbols('x y a b c k r K V e C R Y u w d')
f=r*V*(1-V/K)
zero('log odds',s.diff(s.log(V/(K-V)),V)*f*(1-e*C)-r*(1-e*C))
zero('clearance',s.diff((1-s.exp(-k*x))/k,x)-s.exp(-k*x))
zero('exposure gradient',s.diff(10*(1-x)*a+5*b+10*x*c,x)-10*(c-a))
zero('Radiation split',a*6+b*36-(a*6*x+b*36*x**2+a*6*(1-x)+b*36*(1-x)**2)-72*b*x*(1-x))
zero('flow',s.diff(1+(Y-1)*s.exp(-r*x),x)+r*(Y-1)*s.exp(-r*x))
zero('LQ decomposition',u*(1+R*(w*Y-1))-u*(1-R)-u*w*R*Y)
zero('LK transform',s.diff(K/V,V)*(f-e*C*V)-((e*C-r)*(K/V)+r))
zero('PSI gap',(V-(1-u)*V*(1-V/K))-u*V-(1-u)*V**2/K)
zero('Emax odds',s.diff(s.log(V/(K-V)),V)*(f-e*C*V/(d+V))-(r-e*C*K/((d+V)*(K-V))))
check('interior split',10*Q(3,4)*3+5*2+10*Q(1,4)>10*Q(1,2)*3+5*2+10*Q(1,2))

out = dict(problem_id='how-mathematical-forms-chemotherapy-radiothera-251115932', tool='SymPy', checks=checks, verified=True,
           source_sha256='cdd6a51b9207859bf88991f248d405dc8e3251482d0cf3c3e12f812b2afbb2b3', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
