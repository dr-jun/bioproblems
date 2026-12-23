# PMC10798558 · Fig. 1D, Bayesian negative binomial regression in single-cell analysis, lineage tracing · https://pmc.ncbi.nlm.nih.gov/articles/PMC10798558/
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

x,y,z,t,a,b,c,h=s.symbols('x y z t a b c h')
M=s.Matrix([[x,1,0,0],[y,1,0,0],[z,0,1,0],[t,0,0,1]])
check('one varying lineage',M.det(),x-y)
N=M.extract([0,2,3],[0,1,2,3])
check('full indicator rank',N[:,1:].det(),1)
u=s.Matrix([1,-x,-z,-t])
for j,v in enumerate(N*u):check('null direction '+str(j),v)
check('contrast shift',(a-h*x)-(b+h)-(a-b),-h*(1+x))
check('sample size',55+228+113,396)
for k in [0,1,2]:check('same positive mean '+str(k),(N.subs({x:1,z:1,t:1})*s.Matrix([2,1,1,1]))[k],3)

payload = dict(problem_id='tenascin-expressing-touch-dome-6sciadvadi5791', tool='SymPy', verified=True,
               source_sha256='7ab7666ed651b4945f47b3579e7b3df31356553cf7244b75f550e08b9987040a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
