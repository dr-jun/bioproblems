"""Independent exact checks for SaturatedChannels. stationarity_partials, convexity_proof, prop:pointwise_minimizers and affine comparison."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

a,X,Y=s.symbols('a X Y',positive=True)
P=s.symbols('P',real=True)
H=lambda x:a*x+P*x/(1+x)
check('derivative',s.simplify(s.diff(H(X),X)-a-P/(1+X)**2)==0)
check('curvature',s.simplify(s.diff(H(X),X,2)+2*P/(1+X)**3)==0)
check('global optimality residual',s.cancel((H(Y)-H(X))*(1+X)*(1+Y)-a*(1+X)*(Y-X)**2-(Y-X)*(a*(1+X)**2+P))==0)
check('regular interior',s.simplify(s.diff(H(X),X,2).subs(P,-a*(1+X)**2)-2*a/(1+X))==0)
check('separable channels',s.diff(H(X)+H(Y),X,Y)==0)
for p,x in [(0,0),(-1,0),(-4,1),(-9,2),(-10,2)]:
    check('unit weight cap two '+str(p),s.Min(2,s.Max(0,s.sqrt(-p)-1))==x)

result = dict(problem_id="optimal-chemo-immunotherapy-scheduling-hybrid-260911213", tool="SymPy", verified=True, checks=checks,
              source_sha256="fbd5cb689467e981d348d954aa6b2babf67f71cf234a3c0a10f78e30518643e8")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
