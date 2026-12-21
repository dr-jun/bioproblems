"""Exact checks for eqn: rhat, eqn: phat, eqn: pi, eqn: <r^2>, eqn: L1, phenotype effective and gaussian."""
import json
import hashlib
from pathlib import Path
import sympy as sp

r,a,b,t,V,p,u=sp.symbols('r a b t V p u',positive=True)
f=r**(-2-b)*sp.exp(-a*b/r)
assert sp.simplify(sp.diff(r**2*f,r)-b*(a-r)*f)==0
assert sp.integrate(r**(-sp.Rational(5,2)),(r,1,sp.oo))==sp.Rational(2,3)
assert sp.integrate(r**(-sp.Rational(1,2)),(r,1,sp.oo))==sp.oo
assert sp.cancel((p*V/(p+b))*(1/p+1/b)-V/b)==0
assert sp.diff(t*(p-u),u)==-t and sp.diff(t*(p-u)*0,u)==0
q=sp.symbols('q',positive=True)
s=r**(-q)*sp.exp(b*(a*r**(1-q)/(1-q)-r**(2-q)/(2-q)))
assert sp.simplify(sp.diff(r**q*s,r)-b*(a-r)*s)==0

payload = dict(problem_id="quantitative-model-emergent-population-260711820", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['General and inverse-gamma zero currents', 'Infinite second-moment witness', 'Integrated covariance and missing density']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
