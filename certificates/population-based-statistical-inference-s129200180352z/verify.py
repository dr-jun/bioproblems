# PMC5918460 · Equations (1)–(6), patient-wise prevalence differences and likelihood ratio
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


p,q,r,x=s.symbols('p q r x')
d=[1-p-q+r,p-r,q-r,r]
zero('normalization',sum(d)-1)
zero('first',d[1]+d[3]-p)
zero('second',d[2]+d[3]-q)
zero('weak order',d[0]+d[1]+d[3]-(1-q+r))
zero('independent',d[2].subs(r,p*q)-(1-p)*q)
zero('expectation',d[1]-d[2]-p+q)
for z in [0,Q(1,4),Q(1,2)]:
    sub={p:Q(1,2),q:Q(1,2),r:z}
    test('feasible '+str(z),all(i.subs(sub)>=0 for i in d),1-Q(1,2)+z)


payload = dict(problem_id='population-based-statistical-inference-s129200180352z', source_xml_sha256='fa5a406efa1ce0371309eab7e987b43b6915ed8555720bd42ecc5c803f729550',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
