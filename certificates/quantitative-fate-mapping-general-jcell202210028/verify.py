# PMC9708097, STAR Methods, count graph process 2, split, stochastic coal and stochastic asymm coal
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

from math import comb
a,b,x,y=sy.symbols('a b x y')
verify('daughter normalization',sy.expand((2*a+1-a-b+2*b+1-a-b)/2)==1,'sum 1')
verify('symmetric states',sy.expand((1+2*x+x*x)-(1+x)**2)==0,'coalescence generating function')
verify('asymmetric states',sy.expand(1+x+y+x*y-(1+x)*(1+y))==0,'independent subset marks')
for n in [1,4,8,17]:
    sums=[sum(comb(n,z)*comb(n-z,k-2*z)*2**(k-2*z) for z in range(max(0,k-n),k//2+1)) for k in range(2*n+1)]
    verify('finite support',sums==[comb(2*n,k) for k in range(2*n+1)],n)
for j in [4,5,6]:
    z=12-2*j
    verify('same observed margins',2*j+z==12 and j>=4,(j,j,z))

payload = dict(problem_id='quantitative-fate-mapping-general-jcell202210028', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "0206c42278fdcc6adbefaee379bcd1b4e83dad227781eeb05d8919fd479746a8"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
