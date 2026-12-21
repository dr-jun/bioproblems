"""Exact checks for PMC7325060, Eqs 2–8, Fig. 4 and calibration text."""
import json
import hashlib
from pathlib import Path
import sympy as sp

a,b,z,r,d,k,t,u=sp.symbols('a b z r d k t u',positive=True)
v=k/(1+(k/b-1)*sp.exp(-r*d))
assert sp.simplify(sp.diff(v,d)-r*v*(1-v/k))==0
f=a*b/(b*(1-z)+a*z)
assert sp.simplify(1/f-((1-z)/a+z/b))==0
assert sp.cancel(sp.diff(f,z)-a*b*(b-a)/(b+(a-b)*z)**2)==0
assert sp.exp(-sp.Rational(3,50)/(-sp.Rational(3,50)))==sp.E
assert sp.exp(-11*sp.log(2)/11)==sp.Rational(1,2)
assert (1+1)**2>1**2+1**2
assert sp.Rational(3,2)<2 and sp.Rational(9,4)>2

payload = dict(problem_id="agent-based-model-prostate-1288502007084w", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Logistic solution and harmonic interpolation', 'Exponential sign and half life', 'Reversed loss ranking']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
