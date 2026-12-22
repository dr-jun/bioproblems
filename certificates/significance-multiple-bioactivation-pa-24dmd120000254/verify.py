# PMC7841419 · Results fractional bioactivation, Tables 1 and 2, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC7841419/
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

V,K,t=s.symbols('V K t',positive=True)
check('Michaelis efficiency',s.limit(V*t/(K+t)/t,t,0),V/K)
for h in [R(6,5),R(3,2),s.Integer(2)]:
    f=V/K*t**(h-1)/(1+t**h)
    check('Hill low '+str(h),s.limit(f,t,0),0)
    check('Hill derivative '+str(h),s.diff(f,t),V/K*t**(h-2)*(h-1-t**h)/(1+t**h)**2)
for i,(v,b) in enumerate([(380,53),(500,70),(12,2),(18,3)]):
    check('rounded part '+str(i),s.floor(R(1000*v,7110)+R(1,2)),b)
check('combined',s.floor(R(910000,7110)+R(1,2)),128)
check('text total tenths',38+50+2+3,93)
check('table total tenths',53+70+2+3,128)

payload = dict(problem_id='significance-multiple-bioactivation-pa-24dmd120000254', tool='SymPy', verified=True,
               source_sha256='045b6dd8dcd223989563485620e01085714ab50617f002f770435eccfa45da37', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
