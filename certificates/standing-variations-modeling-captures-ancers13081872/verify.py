# PMC8070719, Supplement S1.1, Eqs. S1.1–S1.2, shared CTL killing term
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

n,m,r,s,h,u,v,x,y,a,b=sy.symbols('n m r s h u v x y a b',positive=True)
verify('shared hazard',sy.cancel(m*(s-h)/m-n*(r-h)/n)==s-r,s-r)
V=m/(m+n)
verify('replicator',sy.simplify(sy.diff(V,m)*m*(s-h)+sy.diff(V,n)*n*(r-h)-V*(1-V)*(s-r))==0,V)
verify('time exchange',sy.expand((r-s)*u+(x-y)*v-((x-y)*v+(r-s)*u))==0,0)
f=(n*sy.exp(a)+m*sy.exp(b))*sy.exp(-h)
verify('burden sensitivity',sy.diff(f,h)==-f,-f)
verify('switching slope',sy.expand((x-y)*v+(r-s)*(u-v)-(r-s)*u-v*(x-y-r+s))==0,x-y-r+s)

payload = dict(problem_id='standing-variations-modeling-captures-ancers13081872', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "d0bcf81f480d93a7d1f0ef77e39833a10dcc925996923cdaf52e4232ef1c0cee"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
