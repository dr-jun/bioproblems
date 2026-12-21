# arXiv:1111.5814, growth and growth2, Figs Growth curves and Surface model
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

t,r,d,L,k,a=sy.symbols('t r d L k a',positive=True)
for g in [k,-k,sy.S.Zero]:
    x=r+d*L*t if not g else (r+3*d*L/g)*sy.exp(g*t/3)-3*d*L/g
    v=4*sy.pi*x**3/3
    verify('radius and volume '+str(g),x.subs(t,0)==r and sy.simplify(v.diff(t)-g*v-4*sy.pi*d*L*x**2)==0,x)
verify('shell remainder',sy.expand(3*r**2*L-r**3+(r-L)**3)==3*r*L**2-L**3,3*L**2*r-L**3)
verify('parameter ambiguity',sy.simplify((a*d)*(L/a)-d*L)==0,'product')

payload = dict(problem_id='stress-clamp-experiments-multicellular-11115814', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "6d47b14c47e43288b60e376f1899f958f02e85e6341342c44b76dec2a63cbc53"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
