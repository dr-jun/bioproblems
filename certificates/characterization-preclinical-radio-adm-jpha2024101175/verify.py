# PMC12151198 · In vitro clearance, equations (1)–(11), Table of hepatic clearance predictions · https://pmc.ncbi.nlm.nih.gov/articles/PMC12151198/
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

a,q,b,c,h=s.symbols('A Q B C H',positive=True)
F=lambda x:q*x/(q+x)
check('extraction',F(a)/q,a/(q+a))
check('inverse',F(q*h/(q-h)),h)
check('Eq9 binding correction',F(a*b/c),q*a*b/(q*c+a*b))
check('relative order',F(a*b/c)-F(a),q*q*a*(b-c)/((q*c+a*b)*(q+a)))
check('sensitivity',s.diff(F(a),a),q**2/(q+a)**2)
check('saturation',s.limit(F(a),a,s.oo),q)
check('minus sign below',R(2,1-2),-2)
check('minus sign above',R(2,2-1),2)
check('nonphysical deficit',a*q/(a-q)-q,q**2/(a-q))

payload = dict(problem_id='characterization-preclinical-radio-adm-jpha2024101175', tool='SymPy', verified=True,
               source_sha256='d8b39f95dbc85c437a9ff2104a538030ee09365de606f3f5ceaa8f5c03c9a697', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
