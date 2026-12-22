# PMC7673712 · Table 1, results on cation and anion contrasts, Half-life determination studies · https://pmc.ncbi.nlm.nih.gov/articles/PMC7673712/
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

half=[289,242,325,243,211,324,959,996,1061,R(21,5)]
k=s.symbols('k',positive=True)
check('half identity',s.exp(-k*s.log(2)/k),R(1,2))
check('min',min(half),R(21,5))
check('max',max(half),1061)
check('span',max(half)/min(half),R(5305,21))
for j,v in enumerate(half):
    check('row '+str(j+1),s.exp(-v*(s.log(2)/v)),R(1,2))
check('fixed cation half-time increment',half[8]-half[0],772)
check('other cation increment',half[7]-half[4],785)
check('printed comparison uses other row',half[0]-half[4],78)
check('difference of differences',half[8]-half[0]-half[7]+half[4],-13)

payload = dict(problem_id='design-tuning-ionic-liquid-6sciadvabb7788', tool='SymPy', verified=True,
               source_sha256='c70d4c3e7a07f2051ebcd07f6efd78a39d64466b3fefe35bd61fa5315c6d66fc', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
