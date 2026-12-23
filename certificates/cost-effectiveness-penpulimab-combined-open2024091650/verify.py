# PMC11883829 · Model structure, Tables 1–3, Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11883829/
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

t=s.Symbol('t',positive=True)
# conventional Weibull cumulative hazard lambda*t^gamma
a,b=R(681,10000),R(252,10000)
x,y=R(1108,1000),R(1318,1000)
check('log hazard-ratio slope',s.simplify(s.diff(s.log(a*t**x/(b*t**y)),t)),(x-y)/t)
check('at 100 months',int(bool((a/b)**100>100**21)),1)
check('at 120 months',int(bool((a/b)**100<120**21)),1)
check('control, month 1',int(bool(R(4592,1000)**2790<R(19474,1000)**1674)),1)
check('cost increase cents',2483504-2111732,371772)
check('threshold loss buffer',38052*42-371773,1226411)
check('reported gain within rounding',int(bool(abs(R(371772,862578)-R(43,100))<R(1,200))),1)

payload = dict(problem_id='cost-effectiveness-penpulimab-combined-open2024091650', tool='SymPy', verified=True,
               source_sha256='2d8502b9fd438da01e4eba1b47e8947695e30adcb2ccf3bfb50ec2def62a0b6b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
