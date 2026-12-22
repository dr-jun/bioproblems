# PMC8614794 · §§2.2–2.4, Eqs. (1)–(8) · https://pmc.ncbi.nlm.nih.gov/articles/PMC8614794/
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

x,y,t,c,d=s.symbols('x y t c d',positive=True)
check('internal midpoint',x*x+y*y-2*((x+y)/2)**2,(x-y)**2/2)
check('lower member weighted',((x+y)/2+x)/2,(3*x+y)/4)
check('six equal scores',((6*x)/6+x)/2,x)
check('one zero five max',((R(5,6))+0)/2,R(5,12))
check('outer plateau',(c+c)/2,c)
check('outer loss',c-(c+d)/2,(c-d)/2)
check('viability threshold',(c+d)/2-t,(d-(2*t-c))/2)
check('baseline cancellation',(x/c)/(y/c),x/y)

payload = dict(problem_id='computer-aided-design-identifying-iology10111115', tool='SymPy', verified=True,
               source_sha256='a9317f342c19707dfe8439abfb28f983711369070124a1e133f49fdde55aee1d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
