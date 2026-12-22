# PMC10925492 · Final population pharmacokinetic model, CL/F and V/F, simulations · https://pmc.ncbi.nlm.nih.gov/articles/PMC10925492/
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

u=s.symbols('u',positive=True)
h=R(76,125)
C=R(276,10)*u**3
V=854*u**4
check('ARI multiplier',1-R(392,1000),h)
check('same-weight clearance ratio',h*C/C,h)
check('elimination rate',C/V,R(69,2135)/u)
check('area ratio at equal input',(1/(h*C))/(1/C),R(125,76))
check('half time relative',V/(h*C)/(V/C),R(125,76))
check('input proportional to weight',u**4/C,u/R(276,10))
check('uniform weight scaling factor',C.subs(u,2*u)/C,8)
check('fixed model area recovery',h/(h*C),1/C)

payload = dict(problem_id='aripiprazole-olanzapine-population-pha-2147ndts455183', tool='SymPy', verified=True,
               source_sha256='1330bc406824b7eb8a43fdb36f41156c1ca7ffc0a2d7ceb939ab82d11805d34f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
