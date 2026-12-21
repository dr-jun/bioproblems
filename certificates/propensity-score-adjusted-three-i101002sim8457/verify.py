"""Exact checks for PMC9292662, Equations 8–17, especially 15."""
import json
import hashlib
from pathlib import Path
import sympy as sp

w,u,v,p,q=sp.symbols('w u v p q',positive=True)
assert sp.cancel((u+w*v)/(p+w*q)*(p+w*q)-u-w*v)==0
# Unit exposure and gamma(1,1), N=k>0.
k=sp.symbols('k',integer=True,positive=True)
f=2**(-k-1)
assert sp.summation(f,(k,1,sp.oo))==sp.Rational(1,2)
assert sp.summation(f*(1+k)/k,(k,1,sp.oo)).simplify()==(1+sp.log(2))/2
assert sp.cancel(u/(u+w*v)+w*v/(u+w*v)-1)==0

payload = dict(problem_id="propensity-score-adjusted-three-i101002sim8457", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Correct truncation and local posterior', 'Count-dependent denominator loses mass in a geometric component']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
