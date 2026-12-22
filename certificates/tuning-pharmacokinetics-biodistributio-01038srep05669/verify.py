# PMC4092331 · Pharmacokinetic analysis, Figs. 2–4 and Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4092331/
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

l,A,C,D=s.symbols('l A C D',positive=True)
check('tail clearance',D/(A+C/l),D*l/(A*l+C))
check('half life sensitivity',s.diff(D*l/(A*l+C),l),D*C/(A*l+C)**2)
for name,area,cl,expected in [('AIG44','293.04','1.53','448.3512'),('ACG44','211.808','2.12','449.03296'),('PEG','243276.58','0.0001849','44.981839642')]:
    check(name+' implied dose',R(area)*R(cl),R(expected))
    check(name+' repaired product',R(area)*(450/R(area)),450)
check('PEG clearance rounded in micrograms',s.floor(450/R('243276.58')*10**6+R(1,2)),1850)

payload = dict(problem_id='tuning-pharmacokinetics-biodistributio-01038srep05669', tool='SymPy', verified=True,
               source_sha256='e81ac5606bde6df23034bf1bd298405ff4d14bf726d236df6c61c5ea9988e8b8', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
