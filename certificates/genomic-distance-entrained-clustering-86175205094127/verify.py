"""Reproducible checks for PMC2946304 · Methods, genomic distance-entrained clustering, two displayed equations and Additional file 7."""
import hashlib
import json
from pathlib import Path
import sympy as s
Q = s.Rational
checks = {}


def check(name, predicate, value=True):
    if not bool(predicate) or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expression):
    check(name, s.simplify(expression) == 0, 0)


r,x,h,a,l,g=s.symbols('r x h a l g',real=True)
G=1/(1+s.exp(a*(x-h)))
H=2/(1+s.exp(2*s.pi*r))
d=l*g*H+(1-l*g)*(1-r)
zero('distance weight',G-1+1/(1+s.exp(-a*(x-h))))
zero('weight derivative',s.diff(G,x)+a*G*(1-G))
zero('decreasing in correlation',s.diff(d,r)+(1-l*g)+4*l*g*s.pi*s.exp(2*s.pi*r)/(1+s.exp(2*s.pi*r))**2)
zero('complement',d+d.subs(r,-r)-2)
zero('zero correlation',d.subs(r,0)-1)
zero('midpoint',G.subs(x,h)-Q(1,2))
zero('derivative with distance',s.diff(d.subs(g,G),x)+a*l*G*(1-G)*(H-(1-r)))
zero('nonzero diagonal',d.subs({x:0,r:1})-2*l*g/(1+s.exp(2*s.pi)))
check('gene spacing order',Q(1,4)*(0-10)<0<Q(1,4)*(20-10))


payload = dict(problem_id='genomic-distance-entrained-clustering-86175205094127', source_xml_sha256='3c52a4fbbb0d558d95ed67abf2c314da8dc3ab91363ee8f7f732f44cbf086cfe',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
