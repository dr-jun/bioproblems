# PMC7813881 · Biphasic material Eqs. (7)–(11), mechanosensing Eq. (13)
import json, hashlib
from pathlib import Path
import sympy as s

Q = s.Rational
checks = {}


def test(name, claim, value=True):
    if not claim or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expr):
    test(name, s.simplify(expr) == 0, 0)


p,g,E,v,L,r,t,tau=s.symbols('p G E nu L r t T',positive=True)
e=s.symbols('strain',real=True)
axial=L*e*(1-2*v)+2*g*e
lateral=L*e*(1-2*v)-2*g*v*e
zero('eliminate lambda',axial-lateral-2*g*(1+v)*e)
zero('printed value at quarter', (E/(2*(1-v))).subs(v,Q(1,4))-2*E/3)
zero('corrected at quarter',(E/(2*(1+v))).subs(v,Q(1,4))-2*E/5)
relax=E*(1-r*(1-s.exp(-t/tau)))/(1-r)
zero('instantaneous',relax.subs(t,0)-E/(1-r))
zero('long term',s.limit(relax,t,s.oo)-E)
zero('relaxation rate',s.diff(relax,t)+E*r*s.exp(-t/tau)/(tau*(1-r)))
for x,y in [(-1,1),(0,1),(Q(1,2),Q(1,2)),(1,0),(2,0)]:
    zero('pressure '+str(x),s.Min(1,s.Max(1-x,0))-y)


payload = dict(problem_id='impact-tumor-parenchyma-biomechanics-41598020787807', source_xml_sha256='42a14b48be9a7428797462de6ebbf751ce53a8e08a2dce891a2d505f9ef8ec9f',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
