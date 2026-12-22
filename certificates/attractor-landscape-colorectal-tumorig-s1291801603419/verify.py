# PMC5072344 · Genetic algorithm, Fitness formula and attractor basins · https://pmc.ncbi.nlm.nih.gov/articles/PMC5072344/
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

n,x,b=s.symbols('n x b',positive=True)
check('loss per extra target',b**3*((n-x)**2-(n-x-1)**2),b**3*(2*(n-x)-1))
check('perfect blocked all',2*(5-5)**2,0)
check('perfect four',2*(5-4)**2,2)
check('near perfect one',R(3,4)**3*(5-1)**2,R(27,4))
check('perfect jump',2*(n-x)**2-s.limit(b**3*(n-x)**2,b,1,dir='-'),(n-x)**2)
for count in range(6):
    check('complete basin '+str(count),2*(5-count)**2,[50,32,18,8,2,0][count])

payload = dict(problem_id='attractor-landscape-colorectal-tumorig-s1291801603419', tool='SymPy', verified=True,
               source_sha256='9cf9839e3ae2bf1fa0b349344fa2be9492f1dd556bd10f0c01c17fd27458ce55', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
