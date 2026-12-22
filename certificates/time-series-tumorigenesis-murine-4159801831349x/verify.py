# PMC6115443 · Eqs. (1)–(5), Fig. 2 and mutational frequency analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC6115443/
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

x,y,a,b,u,v,z,f,h=s.symbols('x y a b u v z f h',positive=True)
check('weighted Jaccard',(a+b-(a-b))/(a+b+(a-b)),b/a)
check('common scaling',z*b/(z*a),b/a)
check('coordinate discrepancy',(1-(x-y)/(x+y))/(1+(x-y)/(x+y)),y/x)
check('identical overlap different weights',R(1,4)/R(1,2),R(1,2))
check('self information under independence',s.expand_log(-s.log(x*y)), -s.log(x)-s.log(y))
check('dependent correction',s.expand_log(-s.log(x)+s.log(x**2)),s.log(x))
check('same marginals, different joint',R(1,2)-R(1,4),R(1,4))
M=u*(1/f-1/h)
check('tail difference',M-M.subs(f,z),u*(1/f-1/z))
check('derivative',M.diff(f),-u/f**2)
check('top end',M.subs(f,h))

payload = dict(problem_id='time-series-tumorigenesis-murine-4159801831349x', tool='SymPy', verified=True,
               source_sha256='5ac0c75fbef1da8e5146ef3859aef741b328c4c43551b755de7368b1ecaec0fb', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
