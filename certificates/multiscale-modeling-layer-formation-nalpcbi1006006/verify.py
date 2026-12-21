# PMC5843350 · Cell lineage model, Eqs. 1–3 and 8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5843350/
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

p,q,a,b,c,d,z,k=s.symbols('p q a b c d z k')
F=s.Matrix([(2*p-1)*a,2*(1-p)*a+(2*q-1)*b,2*(1-q)*b-c,c-d])
check('flux balance',sum(F),a+b-d)
for i,x in enumerate(F):
    check('four layer branch '+str(i),x.subs({p:R(1,2),a:(1-2*q)*b,c:(2-2*q)*b,d:(2-2*q)*b}),0)
    check('basal extinction branch '+str(i),x.subs({a:0,q:R(1,2),c:b,d:b}),0)
check('feedback threshold',s.factor(2*(p+k/(1+z))-1),((2*p-1)*(1+z)+2*k)/(1+z))

payload = dict(problem_id='multiscale-modeling-layer-formation-nalpcbi1006006', tool='SymPy', verified=True,
               source_sha256='07ac5ecccfbcc0e63ff2bded9a84fd62021c0b1873c53b0ad11716466e34accc', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
