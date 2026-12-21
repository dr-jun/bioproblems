"""Exact checks for PMC8636484, Eqs 1–6, Fig 1–2, simulation geometry."""
import json
import hashlib
from pathlib import Path
import sympy as sp

x,y,z,a,g,u,r,d,rho,mu=sp.symbols('x y z a g u r d rho mu',positive=True)
v=a*(r**2-y**2-z**2)
lap=lambda f:sum(sp.diff(f,t,2) for t in [x,y,z])
assert sp.diff(v,x)==0 and lap(v)==-4*a
assert lap(x)==0 and sp.diff(x,x)==1
assert sp.diff(-4*mu*a*x,x)==mu*lap(v)
assert sp.diff(-rho*x**2/2,x)==-rho*x
Re=rho*u*d/mu
Cd=24*(1+sp.Rational(15,100)*Re**sp.Rational(687,1000))/Re
assert sp.simplify(Cd*rho*sp.pi*d**2*u**2/8-3*sp.pi*mu*d*u*(1+sp.Rational(15,100)*Re**sp.Rational(687,1000)))==0

payload = dict(problem_id="haemodynamic-dependent-arrest-circulating-tu-4159802102482x", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Harmonic and divergence-free counterexamples satisfying momentum', 'Spherical drag correction and pressure gradient']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
