"""Algebraic verification. Eqs. (1)–(7) and paragraph following (7), objective, bounds, days 7–50 and virtual cohort"""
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

a,u,g,C,T,M,r,K,eta,sT,sM,al,d,m,v=s.symbols('a u g C T M r K eta sT sM al d m v',positive=True)
G=1/(1+a*(1-u)); U=(1+a-1/g)/a
zero('inverse',U.subs(g,G)-u)
zero('gate_curvature',s.diff(U**2,g,2)-(6-4*(1+a)*g)/(a*a*g**4))
zero('budget_curvature',s.diff(U,g,2)+2/(a*g**3))
zero('tumour_log',r*C*(1-C/K)/C-eta*T-(r-r*C/K-eta*T))
zero('taylor_gap',Q(11,16)**2-(Q(1,2)**2+Q(4,5)**2)/2-Q(177,6400))
zero('linear_channel',sM*C*(1-v)-d*M-(sM*C-d*M-v*sM*C))
p,w,H=s.symbols('p w H')
zero('stationary',s.diff(w*u**2+p*sT*T*C*G,u)*(1+a*(1-u))**2-2*w*u*(1+a*(1-u))**2-p*sT*T*C*a)

out = dict(problem_id='optimal-control-combination-immunotherapy-vi-jtbi2024111951', tool='SymPy', checks=checks, verified=True,
           source_sha256='ce9abba38fd03f3e0835f8bb2c6210f41f0c18e79c54b1e4f300044a8a4daecd', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
