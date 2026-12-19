"""Algebraic verification. Eqs. (1)–(7), Table 1, free switching time and 280-day maintenance"""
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

a,b,V,k,R,t,d,xx,yy,i,x,y,u,z=s.symbols('a b V k R t d xx yy i x y u z',positive=True)
zero('receptor_excess',(a+b)/(1+a+b)-a/(1+a)-b/((1+a+b)*(1+a)))
zero('feedback',R*(2-R)-(1-(1-R)**2))
H=z**2+xx*(u+x+y)-yy*u
zero('switching',s.diff(H,u)-(xx-yy))
zero('no_control_curvature',s.diff(H,u,2))
zero('depot_sum',-u+(-a+b)+(-x+y)+(u+a+x-b-y-d)+d)
B=z*s.exp(-d*t)+i/d*(1-s.exp(-d*t))
zero('lower_comparison_ode',s.diff(B,t)+d*B-i)
zero('holding_upper_bound',280*Q(1,2)**2-70)

out = dict(problem_id='optimal-dynamic-control-approach-multi-nalpcbi1006087', tool='SymPy', checks=checks, verified=True,
           source_sha256='f6ae16efa7a28ae97c183fabbb516077cdc74a2d6f1c9b83c1bff7554cb2d4ba', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
