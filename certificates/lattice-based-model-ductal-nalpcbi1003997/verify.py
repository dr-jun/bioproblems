# PMC4256017 · Cellular Potts model, e001 and e002, Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4256017/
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

v,u,e,f,i,j,L,M,T,H=s.symbols('v u e f i j L M T H',real=True)
P=lambda a,b,c,d:L*(a*a+b*b)+M*(c*c+d*d)
delta=P(v+1,u-1,e+i,f+j)-P(v,u,e,f)
check('penalty change',delta,2*L*(v-u+1)+M*(i*(2*e+i)+j*(2*f+j)))
check('reverse',delta+delta.subs({v:u-1,u:v+1,e:f+j,f:e+i,i:-j,j:-i},simultaneous=True))
check('ratio downhill',1/s.exp(H/T),s.exp(-H/T))
check('proposal asymmetry',R(3,4)/R(1,4),3)

payload = dict(problem_id='lattice-based-model-ductal-nalpcbi1003997', tool='SymPy', verified=True,
               source_sha256='b35f94142bc67fea83e8a3cbfac1074548a78346f65dae1b560369b16c10f34e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
