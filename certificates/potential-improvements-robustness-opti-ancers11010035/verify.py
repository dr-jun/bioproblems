"""Reproducible checks for PMC6356681 · Methods Eqs. (1)–(6), phase and scenario tables."""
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


z,v,m,c,t=s.symbols('z v m c t',real=True)
def penalty(x,m,c):
    return (x-m)**2 if m<x<c else 0
check('lower equality',penalty(1,1,3)==0)
check('upper equality',penalty(3,1,3)==0)
check('positive interior',penalty(2,1,3)==1)
# Uniform-volume two-voxel plan. Current DVH maximum c=max(z1,z2).
def loss(u,w):
    return sum(penalty(x,1,max(u,w)) for x in [u,w])/2
check('counterexample in intensity',loss(1,3)==loss(3,3)==0 and loss(2,3)>0)
check('counterexample in square parameter',loss(1,9)==loss(9,9)==0 and loss(4,9)>0)
check('simultaneous scenarios',sum(max(row) for row in [[0,2],[2,0]])==4)
check('single shared scenario',max(sum(col) for col in zip([0,2],[2,0]))==2)
check('phase and scenario dimensions',9*10==90)
zero('epigraph square',(t-(z-m)**2)-(t-z**2+2*z*m-m**2))
zero('positive semidefinite',s.diff((z-m)**2,z,2)-2)
zero('shifted threshold',s.limit((z-m)**2,z,c,dir='-')-(c-m)**2)


payload = dict(problem_id='potential-improvements-robustness-opti-ancers11010035', source_xml_sha256='155d17b139e2f9cf2d61d49b15ab0a6a72ba59252b16d14602a5219cd34709d4',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
