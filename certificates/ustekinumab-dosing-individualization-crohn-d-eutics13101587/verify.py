"""Exact checks for PMC8538292, PK-PD model, parameter table footnote a and simulation endpoints."""
import json
import hashlib
from pathlib import Path
import sympy as sp

C,F,k,E,L,a,b,t,x=sp.symbols('C F k E L a b t x',positive=True)
H=lambda y:1+E*y/(C+y)
R=lambda y:F*H(y)/H(L)
f=R(a)+(x-R(a))*sp.exp(-k*t)
assert sp.simplify(sp.diff(f,t)-k*(R(a)-f))==0
assert sp.simplify(R(b)-R(a)-F*E*C*(b-a)/((C+b)*(C+a)*H(L)))==0
assert sp.simplify(R(L)-F)==0
assert sp.simplify(f.subs(t,0)-x)==0

payload = dict(problem_id="ustekinumab-dosing-individualization-crohn-d-eutics13101587", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Indirect response solution for fixed target and baseline', 'Ordering across arbitrary target levels']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
