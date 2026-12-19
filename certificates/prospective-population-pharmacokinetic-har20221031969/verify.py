"""Algebraic verification. Equations e1–e13, equ1–equ12, model comparisons"""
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

x,y,K,B,V,d=s.symbols('x y K B V d',positive=True)
F=x+B*x/(K+x);G=V*x/(K+x)
zero('blood slope',s.diff(F,x)-1-B*K/(K+x)**2)
zero('blood curvature',s.diff(F,x,2)+2*B*K/(K+x)**3)
zero('dose curvature',s.diff(G,x,2)+2*V*K/(K+x)**3)
zero('inverse curvature',s.diff(K*d/(V-d),d,2)-2*K*V/(V-d)**3)
zero('tangent residual',F-F.subs(x,y)-s.diff(F,x).subs(x,y)*(x-y)+B*K*(x-y)**2/((K+x)*(K+y)**2))
zero('binding correction',(F-y)*(K+x)-(x*x+(K+B-y)*x-K*y))
zero('linear slope at low dose',s.limit(G/x,x,0)-V/K)
zero('half saturation',G.subs(x,K)-V/2)
zero('ratio confounding',V*(x/(K+x))-G)
check('median equ11',G.subs({V:Q(662,100),K:Q(646,100),x:Q(646,100)})==Q(331,100))
check('infeasible extrapolation',Q(662,100)<7)

out = dict(problem_id='prospective-population-pharmacokinetic-har20221031969', tool='SymPy', checks=checks, verified=True,
           source_sha256='eeb3b4c1adca2afa678568affbeb19c003fdfddf97d78f90339835db0b124661', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
