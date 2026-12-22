# PMC7007416 · Methods Equa, verapamil Table 1, epimer comparison · https://pmc.ncbi.nlm.nih.gov/articles/PMC7007416/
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

t,P,A,C,V,Q,F=s.symbols('t P A C V Q F',positive=True)
z=P*A*C/F*(1-s.exp(-F*t/V))
check('mass balance',V*s.diff(z,t)+F*z,P*A*C)
check('outflow deficit',P-F*z/(A*C),P*s.exp(-F*t/V))
check('outlet integrated',s.integrate(F*z,(t,0,t))+V*z,P*A*C*t)
check('static versus online mean ratio',R(208,209),1-R(1,209))
check('dynamic versus online mean ratio',R(195,208),R(15,16))
check('closed chamber',s.limit(z,F,0),P*A*C*t/V)

payload = dict(problem_id='dynamic-vitro-intestinal-barrier-00216019023366', tool='SymPy', verified=True,
               source_sha256='4bfba5f73b6648308fd5de9ab92fb80d7af6ffb04429d8bbc1da444eb27fa8fc', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
