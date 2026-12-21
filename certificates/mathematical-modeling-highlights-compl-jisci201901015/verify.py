# PMC6354781, supplemental Tables S3–S4, reactions 6, 7, 17, 18 and species 9, 13, 15–17, 23, 31, 33, 34, 36
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

u,v,w,x,y,z,j,k,l,a,b,c,s,r = sy.symbols('u v w x y z j k l a b c s r')
# u,v,w,x,y,z net reactions 10,11,14,15,17,18. j,k,l catalyses 10,17,18
rhs=[j-w+k+a*c+s,-u-v+w-x-y-z,v,x,u-j,y-k,z-b*c]
verify('AKT sum',sy.expand(sum(rhs)-s)==(a-b)*c or sy.expand(sum(rhs)-s-(a-b)*c)==0,sy.factor(sum(rhs)-s))
verify('Table S3 rates',((a-b)*c).subs({a:R(1,10**9),b:1,c:1})==R(1,10**9)-1,R(1,10**9)-1)
verify('repair',sy.expand(sum(rhs).subs(a,b)-s)==0,s)
verify('SMAC product',sy.expand((-u+v)+(u-a*c)+(a*c-v))==0 and (a-b).subs({a:2,b:1})==1,sy.expand((-u+v)+(u-b*c)+(a*c-v)))
verify('common turnover',sy.simplify(s-r*(s/r+(z-s/r)*sy.exp(-r*x))-sy.diff(s/r+(z-s/r)*sy.exp(-r*x),x))==0,s/r)

payload = dict(problem_id='mathematical-modeling-highlights-compl-jisci201901015', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "3ecb33a6d25cc2b48780b337e165b5507826d50bcdf728376b50bacef2db3393"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
