"""Exact checks for PMC4461398, EQ1–2, Fig 1D, Methods m1–m2."""
import json
import hashlib
from pathlib import Path
import sympy as sp

import itertools
k,t,t0=sp.symbols('k t t0',real=True)
f=k*(t-t0)**2
assert sp.expand(f.diff(t)-2*k*(t-t0))==0 and f.diff(t).subs(t,t0)==0
for A in itertools.product(range(3),repeat=4):
    for m in range(5):
        err=lambda x:sum(max(0,u-x) for u in A[:m])+sum(max(0,x-u) for u in A[m:])
        B=sorted(A)
        X=[sp.Rational(j,2) for j in range(-2,7)]
        best=min(err(y) for y in X)
        for x in X:
            opt=(m==0 or B[m-1]<=x) and (m==4 or x<=B[m])
            assert bool(err(x)==best)==bool(opt)

payload = dict(problem_id="fractional-killing-arises-variability-252msb20145584", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['FR slope continuity at lag', 'Tied and one-class threshold minimizers on 405 labelled panels']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
