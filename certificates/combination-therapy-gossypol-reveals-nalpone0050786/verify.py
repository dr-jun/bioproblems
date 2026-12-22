# PMC3514173 · MTS assay, Combination Index Analysis and Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3514173/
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

t,c=s.symbols('t c',positive=True)
check('inhibition complement',100*t/c+100*(c-t)/c,100)
check('no effect',100*(c-c)/c,0)
check('half point',100*(c-c/2)/c,50)
for i,v in enumerate([36,87,79,165,126,91,138,157,128,118]):
    check('Table 2 '+str(i),(-1 if v<90 else 1 if v>110 else 0),[-1,-1,-1,1,1,0,1,1,1,1][i])
check('one sided exact tail',s.binomial(4,3)*s.binomial(6,0)/s.binomial(10,3),R(1,30))
check('two sided exact tail',sum(x for x in [s.binomial(4,i)*s.binomial(6,3-i)/s.binomial(10,3) for i in range(4)] if x<=R(1,30)),R(1,30))

payload = dict(problem_id='combination-therapy-gossypol-reveals-nalpone0050786', tool='SymPy', verified=True,
               source_sha256='a866f5879754d27b39ca0d8d5015cc6e1f46879b68482dcd4c0f37d80ecc1748', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
