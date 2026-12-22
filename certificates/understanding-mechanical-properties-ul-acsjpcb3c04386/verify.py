# PMC10641833 · Molecular dynamics observables (1)–(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC10641833/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, expected=0):
    difference = s.factor(value - expected)
    if difference != 0:
        raise AssertionError((name, difference))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

t,d,c,p,q,r,L=s.symbols('t d c p q r L',positive=True)
check('offset limit',s.limit((4*d*t+c)/(4*t),t,s.oo),d)
check('short time subleading',s.limit((4*d*t+s.sqrt(t))/(4*t),t,s.oo),d)
check('bounded motion',s.limit(c/(4*t),t,s.oo))
check('surface offset',L*((p+c)-(q+c+r+c)/2),L*(p-(q+r)/2))
check('relative area',p/q-1,(p-q)/q)
check('isotropy',(3*R(1,3)-1)/2)
check('mixing',100*p/(p+q)+100*q/(p+q),100)

payload = dict(problem_id='understanding-mechanical-properties-ul-acsjpcb3c04386', tool='SymPy', verified=True,
               source_sha256='bc05db44188626c1a8eb54563c5428a86802540f0e2f26ee0a0d439a275cd320', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
