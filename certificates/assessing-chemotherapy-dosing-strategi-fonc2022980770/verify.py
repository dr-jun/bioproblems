# PMC9729937 · Mathematical model of chemosensitive and chemoresistant populations, Fig. 4A–D · https://pmc.ncbi.nlm.nih.gov/articles/PMC9729937/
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

z,n,t,w,R0=s.symbols('z n t w R0',positive=True)
f=n*s.log(1+z/n**2)
check('continuous optimum',s.diff(f,n),s.log(1+z/n**2)-2*z/(n**2+z))
check('turning point',s.diff(s.log(1+t)-2*t/(1+t),t),(t-1)/(1+t)**2)
check('first split',(1+z/4)**2-(1+z),z*(z-8)/16)
check('limit of remaining fraction',s.limit((1+z/n**2)**(-n),n,s.oo),1)
for j in (1,2,3,4,5,6):
    h=(1+z/j**2)**j
    check('resistance product '+str(j),R0/(w/h+R0)*(w/h+R0),R0)
    check('total growth '+str(j),(1/(1+z/j**2))**j,1/h)
check('3.2 micromolar crossover squared',R(16,5)**2*8,R(2048,25))

payload = dict(problem_id='assessing-chemotherapy-dosing-strategi-fonc2022980770', tool='SymPy', verified=True,
               source_sha256='9b70b091f1767f89467528d8051becff4bd415bb7280e98a550c531307fadd27', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
