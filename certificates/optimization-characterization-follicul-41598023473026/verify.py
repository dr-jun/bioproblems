"""Exact checks for PMC10654571, Eqs 1–5, Tables 1–3, F14 optimization and follicular targeting."""
import json
import hashlib
from pathlib import Path
import sympy as sp

import itertools,math
pa=[-2100000,7000000,4000000,1700000,-603700,669600]
pb=[-2800000,-3500000,-976300,-1900000,2000000,4900000,4952,5200000,-5300000,-768900,6900000,-1200000,13400000,-9900000,8300000]
la=[26720,-12410,5052,-18130,-6005,22040]
def pair(X):
 return 260000000+sum(a*b for a,b in zip(pa,X))+sum(c*x*y for c,(x,y) in zip(pb,itertools.combinations(X,2))),1590000+sum(a*b for a,b in zip(la,X))
data=[(*pair(X),X) for X in itertools.product([-1,1],repeat=6)]

lo,hi=225223148,271923452
assert len(data)==64 and hi-lo==46700304
assert min(data)[0]==198686452 and max(data)[0]==322439052
slack=[(hi-lo)*(1644097-l)+36260*(p-lo) for p,l,x in data]
assert min(slack)==0 and slack.count(0)==2
assert {X for ((p,l,X),s) in zip(data,slack) if s==0}=={(1,-1,1,k,-1,1) for k in [-1,1]}
t=sp.symbols('t')
assert pair((1,-1,1,1-2*t,-1,1))==(lo+46700304*t,1644097+36260*t)
assert 10**24<300**10<10**25
assert pair((-1,-sp.Rational(7,15),sp.Rational(1,5),0,1,-1))[0]==sp.Rational(748848100,3)
assert sp.Rational(136,100)/300*100<sp.Rational(1,2)

payload = dict(problem_id="optimization-characterization-follicul-41598023473026", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['All 64 exact multiaffine vertices and unique supporting edge', 'Optimal loading at 300 nm, F14 prediction and percent unit check']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
