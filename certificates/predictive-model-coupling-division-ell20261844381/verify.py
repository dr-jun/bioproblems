# PMC13381794 · Eqs. 1–13 and Figs. 2, 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13381794/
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

a,b,c,u,v,w=s.symbols('parallel oblique perpendicular u v w')
f=lambda x,y,z:(4*x+5*y+11*z)/20
g=lambda x,y,z:(12*x+5*y+3*z)/20
check('E14 mass',f(s.Integer(1),1,1),1)
check('E16 mass',g(s.Integer(1),1,1),1)
check('orientation contrast',g(a,b,c)-f(a,b,c),R(2,5)*(a-c))
check('two stages',g(u,v,w)-f(a,b,c),R(2,5)*(a-c)+g(u-a,v-b,w-c))
check('midpoint decomposition',g(u,v,w)-f(a,b,c),(a+u-c-w)/5+(g(u-a,v-b,w-c)+f(u-a,v-b,w-c))/2)

payload = dict(problem_id='predictive-model-coupling-division-ell20261844381', tool='SymPy', verified=True,
               source_sha256='2d025fd923ba5d58551aabac73d79047ab6735b087531ae882669a01c3c9df1f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
