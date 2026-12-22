# PMC7061528 · Master equation (1)–(6) and kinetic paths · https://pmc.ncbi.nlm.nih.gov/articles/PMC7061528/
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

a,b=s.symbols('a b',positive=True)
M=s.Matrix([[-a,b],[a,-b]])
for i in range(2):
    check('column '+str(i),sum(M[:,i]))
    check('equilibrium '+str(i),(M*s.Matrix([b,a])/(a+b))[i])
check('loss from transpose',sum(M.T.subs({a:2,b:1})*s.Matrix([1,0])),-1)
for n in [3,4,5,8]:
    z=s.prod(n-j for j in range(4))
    check('unordered '+str(n),R(z,24),s.binomial(n,4))
    check('scale '+str(n),R(z,6),4*s.binomial(n,4))

payload = dict(problem_id='quantification-underlying-mechanisms-r-fgene201901388', tool='SymPy', verified=True,
               source_sha256='7dd8765359c15d258b5f6170dc99e4a480c741d670cb53f694f63faee7e6e523', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
