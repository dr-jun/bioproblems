"""Reproducible checks for PMC10691533 · Results, Methods, module preservation analysis, Jaccard equation."""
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


from math import comb
A=set(range(10));B=set(range(4,14));C=set(range(8,18))
def j(X,Y):return Q(len(X&Y),len(X|Y))
p=sum(Q(comb(10,i)*comb(990,10-i),comb(1000,10)) for i in range(6,11))
check('Fisher upper tail under three tests',3*p<Q(1,20),p)
check('relation not transitive',j(A,B)==j(B,C)==Q(3,7) and j(A,C)==Q(1,9))
check('exact conserved edge',Q(8,14+14-8)==Q(2,5))
check('exact specific edge',Q(1,10+11-1)==Q(1,20))
check('small p insufficient',Q(4,16)<Q(2,5))
for a,b in [(10,10),(10,25),(10,24),(500,500),(10,500)]:
    m=(2*(a+b))//7+1
    check('minimal integer '+str((a,b)),7*(m-1)<=2*(a+b)<7*m,m)
    check('attainability '+str((a,b)),(m<=min(a,b))==(5*min(a,b)>2*max(a,b)))


payload = dict(problem_id='multiscale-network-modeling-reveals-101gr278063123', source_xml_sha256='ccce7a050a84cf3a102d383d34150030dea2e471634d9121d4634e84c37cb1b0',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
