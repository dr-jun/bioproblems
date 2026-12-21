"""Exact checks for PMC6445957, Eq 1, Figs 4–5, Dll4 threshold and receptor transcription."""
import json
import hashlib
from pathlib import Path
import sympy as sp

a,x,y,t=sp.symbols('a x y t',positive=True)
f=(1/a+x)/(1+x)
assert sp.cancel(f.subs(x,1)-(1+1/a)/2)==0
assert sp.cancel(f.subs(x,1-2/a)-sp.Rational(1,2))==0
assert f.subs({x:1,a:2})==sp.Rational(3,4)
assert sp.cancel(sp.diff(f,x)-(a-1)/(a*(1+x)**2))==0
assert sp.cancel(f.subs(x,(t-1/a)/(1-t))-t)==0
assert sp.cancel((1+1/a)/2-1/a-(1-1/a)/2)==0

payload = dict(problem_id="computational-modeling-quantify-contri-fphys201900288", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Basal midpoint, counterexample and corrected half maximum', 'Threshold inversion and monotonicity']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
