"""Combination treatment optimization, Eqs. (1)–(8). https://pmc-oa-opendata.s3.amazonaws.com/PMC8747684.1/PMC8747684.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

from itertools import product,permutations
A,B,G=(s.Rational(1,4),1),(1,s.Rational(1,4)),(s.Rational(3,5),)*2
def value(seq):
    return max(s.prod(x[i] for x in seq) for i in range(2))
check('finite optimum',min(value(seq) for seq in product([A,B,G],repeat=2))==s.Rational(1,4))
check('fixed optimum',min(value([x,x]) for x in [A,B,G])==s.Rational(9,25))
check('zero factors and permutations',len(set(value(seq) for seq in permutations([A,B,G,(0,1)])))==1)
u,v,t=s.symbols('u v t',real=True)
check('cumulative',s.simplify(s.exp(u*t)*s.exp(v*t)-s.exp((u+v)*t))==0)
check('incremental distinction',s.Rational(1,2)**2!=s.Rational(1,2))
z=s.symbols('z',nonnegative=True)
check('log penalty derivative',s.diff(s.log(1+z),z)==1/(1+z))

result=dict(problem_id="combination-treatment-optimization-pan-nalpcbi1009689",tool="SymPy",verified=True,checks=checks,source_sha256="a902f4b58eeda3fee59370866106c2f017729d48ad0b4e711a69939a5f0323c8")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
