"""Reproducible checks for PMC4516798 · Cell cycle model, systems m1–m2, Figs. 2–5."""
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


x,y,z,a,b,c,h,p=s.symbols('x y z a b c h p',positive=True)
F=s.Matrix([2*c*z-a*x-c*x*z,a*x-b*y-c*y*z,b*y-c*z-c*z**2])
zero('population',sum(F).subs(y,1-x-z))
J=s.Matrix([[-a,0,2*c],[a,-b,0],[0,b,-c]])
zero('clock equation',(h*s.eye(3)-J).det()-(h+a)*(h+b)*(h+c)+2*a*b*c)
for j,f in enumerate(F):
    zero(f'inferred clock {j}',f.subs({a:h*(2-x)/x,b:h*(1+z)/y,c:h/z}).subs(y,1-x-z))
    zero(f'scaling {j}',f.subs({a:p*a,b:p*b,c:p*c})-p*f)
# All-positive-labelled initial mass tests the printed BrdU derivative.
bad=s.Matrix([2*c*z-a*x-c*x*z,a*x-c*y-c*y*z,b*z-c*z**2])
check('labelled face',sum(bad).subs({x:0,y:1,z:0,c:1})==-1)
G=s.Matrix([2*c*z-a*x-h*x,a*x+h*(1-y)-c*z,-c*z-h*z])
zero('correct labelled fractions',sum(G).subs(y,1-x-z))
zero('incoming division',G[0].subs(x,0)-2*c*z)
zero('label influx',G[1].subs({y:0,h:c*z})-a*x)


payload = dict(problem_id='ccnd1-cdk4-mediated-cycle-084jem20150308', source_xml_sha256='371ef207f398a2afadb4464d3d147b1d75c0bca4633ce38a169bf66b0a716c22',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
