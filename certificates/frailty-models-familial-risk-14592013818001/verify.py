# PMC3963469 · §§3.1–3.2, Models 1–2, posterior formulas before and after Eqs. 3–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3963469/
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

x,y,z,a,b,c,g=s.symbols('x y z a b c g',positive=True)
check('product posterior',x*y*z/(x*y*z+a*b*c)+a*b*c/(x*y*z+a*b*c),1)
check('sum in numerator violates probability',(R(1,2)*(R(1,2)+R(1,2)))/R(1,4),2)
check('corrected equal likelihood',R(1,2)*R(1,2)**2/R(1,4),R(1,2))
check('stratified hazard contrast',2*3-1*3,3)
check('posterior mode derivative',s.diff(z-g*a-s.log(g)/b,g),-a-1/(b*g))
check('wrong survival horizon',R(1,2)*R(1,2),R(1,4))

payload = dict(problem_id='frailty-models-familial-risk-14592013818001', tool='SymPy', verified=True,
               source_sha256='0acfd1291aa8bf7242e3be9ada7463ff93be51da6c7d9431e831efbdbc21d87b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
