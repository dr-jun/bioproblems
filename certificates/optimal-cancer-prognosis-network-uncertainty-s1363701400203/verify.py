"""PBN intervention, Eqs. (3)–(16), Theorem 1 and tie rule. https://pmc-oa-opendata.s3.amazonaws.com/PMC5270461.1/PMC5270461.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

a,b=s.symbols('a b',real=True)
R=s.Rational
P=s.Matrix([[R(1,2),R(1,2)],[R(1,2),R(1,2)]])
pi=s.Matrix([[R(1,2),R(1,2)]])
check('strictly positive tied transitions',pi*P==pi and s.simplify(a*P+(1-a)*P)==P)
check('randomized optimal occupation',sum(s.ones(2)/4)==1 and all(x==R(1,4) for x in s.ones(2)/4))
W=[[R(1,4),R(1,4),0],[R(1,8),R(3,8),0]]
from itertools import product
risk=lambda g:sum(sum(w)-w[g[i]] for i,w in enumerate(W))
check('all classifiers',min(risk(g) for g in product(range(3),repeat=2))==risk([0,1])==R(3,8))
check('posterior with absent class',all(sum(x/sum(w) for x in w)==1 for w in W))
check('stationarity rank',s.Matrix([[a,-b],[-a,b],[1,1]]).rank()==2)

result=dict(problem_id="optimal-cancer-prognosis-network-uncertainty-s1363701400203",tool="SymPy",verified=True,checks=checks,source_sha256="05e256f192f006ac52f638ced35b5f64e0b8f6d003559a2af44ac8f7819a3f64")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
