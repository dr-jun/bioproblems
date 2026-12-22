"""Reproducible checks for PMC4380925 · Prediction of changes in NF-κB from changes in morphology, m1, Fig. 4D."""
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


from itertools import product
r,a,f,u,v,z,h=s.symbols("r a f u v z h")
def y(r,a,f):
    return Q(55,1000)*r-Q(72,100)*a-Q(3,10)*f+Q(199,100)
zero("m1 common units",200*y(r,a,f)-(11*r-144*a-60*f+398))
zero("response plane",y((200*z-398+144*a+60*f)/11,a,f)-z)
zero("two-dimensional invariance",y(r+144*u+60*v,a+11*u,f+11*v)-y(r,a,f))
zero("fold identity fit",y(1,1,1)-Q(41,40))
zero("positive equal predictions",y(1,1,1)-y(1,Q(3,4),Q(8,5)))
zero("time path",s.diff(y(r+144*h,a+11*h,f),h))
for i,j,k in product([-1,1],repeat=3):
    value = y(i,j,k)-y(0,0,0)
    check(f"unit box {i} {j} {k}",abs(value)<=Q(43,40),value)


payload = dict(problem_id='shape-microenvironment-regulate-nuclea-252msb20145644', source_xml_sha256='e4e3da25d4746d2dcd285fe9d8c89af351045aa8e78c9fe254097305d3ebe2f7',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
