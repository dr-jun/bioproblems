# PMC12932482 · Transport clearance Eqs. 1–4, Figs. 5–6, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC12932482/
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

A,B,C,K,V,u,v=s.symbols('A B C K V u v',positive=True)
printed=V*C/(K+B)
source=V*C/(K+C)
check('conditional correction',printed-source,V*C*(C-B)/((K+B)*(K+C)))
check('printed exceeds cap',printed.subs({V:1,C:2,K:1,B:0}),2)
check('source bounded',V-source,V*K/(K+C))
check('source monotonicity',source.diff(C),V*K/(K+C)**2)
for k,f in enumerate([printed,source]):
    check('ABC conservation '+str(k),(-u+v)+(-A+f)+(u-v+A-f))
check('same clearance in equal states',printed.subs(B,C),source)
check('legitimate alternative receiver inhibition',s.diff(printed,B),-V*C/(K+B)**2)

payload = dict(problem_id='regional-absorption-talinolol-mediated-har20261726481', tool='SymPy', verified=True,
               source_sha256='11116d809f2a0249d733d17b8d277723bf2f710ed3fbcf82ede25ca220fc6ef8', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
