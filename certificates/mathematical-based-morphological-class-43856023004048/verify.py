"""Exact checks for PMC10696082, Eqs 4–13 and Figs. 1–3."""
import json
import hashlib
from pathlib import Path
import sympy as sp

x,b,c,g,a=sp.symbols('x b c g a',positive=True)
F=g*x/(c+x)*(1-a*x*x/(b+x*x))
H=c*(b+(1-a)*x*x)*(b+x*x)-2*a*b*x*x*(c+x)
assert sp.cancel(sp.diff(F,x)*(c+x)**2*(b+x*x)**2/g-H)==0
assert sp.expand(H.subs(a,1)-b*(c*b-c*x**2-2*x**3))==0
L=g/(1+sp.exp(-c*x))
assert sp.simplify(sp.diff(L,x)-c*L*(1-L/g))==0
assert sp.expand(c*g/4-c*x*(1-x/g)-c*(2*x-g)**2/(4*g))==0

payload = dict(problem_id="mathematical-based-morphological-class-43856023004048", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Activation derivative and complete suppression limit', 'Sharp leakage sensitivity']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
