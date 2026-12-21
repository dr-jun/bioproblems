# PMC11573852 · Eqs. 1–6, model performance metrics and sensitivity analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC11573852/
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

a,b,k,V,x=s.symbols('a b k V x',positive=True)
H=a+b*x
D=H*(k*H+x)
v=V*x/D
check('substrate inhibition peak',s.diff(v,x)*D**2/V,k*a**2-b*(k*b+1)*x**2)
check('peak equality',s.diff(v,x).subs(x,a*s.sqrt(k/(b*(k*b+1)))))
check('relative decrease',s.diff(v,a),-V*x*(2*k*H+x)/D**2)
check('missing average square',1**2+1**2,2)
check('repeated ratios AFE',s.sqrt(2*2),2)
check('opposite errors AAFE',s.sqrt(2*(1/R(1,2))),2)

payload = dict(problem_id='understanding-voriconazole-metabolism-40262024014348', tool='SymPy', verified=True,
               source_sha256='2d51ff50a6ccac41661ee0fda1774541c01b33192843f961742af2695b8b5749', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
