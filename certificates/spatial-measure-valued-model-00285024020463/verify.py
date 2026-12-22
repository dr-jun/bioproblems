# PMC10824812 · Numerical simulations, Eq. (73), Fig. 1 and FLASH discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC10824812/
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

n,m,r,a,b=s.symbols('n m r a b',nonnegative=True)
rep=lambda z:r*(1+1/(1+z))
conv=lambda z:a*(1-1/(1+z))
check('repair decrement',rep(n)-rep(m),r*(m-n)/((n+1)*(m+1)))
check('conversion increment',conv(m)-conv(n),a*(m-n)/((n+1)*(m+1)))
check('path competition',conv(n)/rep(n),a*n/(r*(n+2)))
check('whole versus separated repair',n*rep(n)+m*rep(m)-(n+m)*rep(n+m),r*n*m*(n+m+2)/((n+1)*(m+1)*(n+m+1)))
check('whole versus separated conversion',(n+m)*conv(n+m)-m*conv(m)-n*conv(n),a*n*m*(n+m+2)/((n+1)*(m+1)*(n+m+1)))
check('new unordered pairs',s.expand_func(s.binomial(n+m,2)-s.binomial(n,2)-s.binomial(m,2)),n*m)
check('published limiting ratio',s.limit((conv(n)/rep(n)).subs({a:R(1,10),r:4}),n,s.oo),R(1,40))

payload = dict(problem_id='spatial-measure-valued-model-00285024020463', tool='SymPy', verified=True,
               source_sha256='4c49d821a02a8c41b1e1e6eabddb02fb0afd5d9e07c2a7755f3125644617a8fe', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
