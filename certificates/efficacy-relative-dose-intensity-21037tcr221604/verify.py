# PMC9372206 · Treatment regimen, Baseline characteristics and grouping, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9372206/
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

x,y,d,t,s0=s.symbols('x y d t S',positive=True)
check('time penalty',d/(s0*t)-d/(s0*(t+y)),d*y/(s0*t*(t+y)))
check('pooling',(x*t+y*d)/(t+d)-x,d*(y-x)/(t+d))
check('threshold exact',R(684,1000),R(171,250))
check('nominal total in 21 days',260*2,520)
check('nominal daily',R(520,21),R(520,21))
check('delay to 31 days, deficit',R(171,250)-R(21,31),R(51,7750))
check('delay to 30 days, excess',R(21,30)-R(171,250),R(2,125))

payload = dict(problem_id='efficacy-relative-dose-intensity-21037tcr221604', tool='SymPy', verified=True,
               source_sha256='365847204d43be4678e39323a49fa4a10782b7202b6e24ca9631a7f593e56206', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
