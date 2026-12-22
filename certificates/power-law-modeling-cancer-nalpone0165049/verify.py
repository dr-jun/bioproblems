# PMC5072688 · Eqs. 3–8, Figs. 3–4, Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5072688/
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

p,q=s.symbols('p q',positive=True)
D=p*s.log(p/q)+(1-p)*s.log((1-p)/(1-q))
check('Eq 6 individual response',s.expand_log(R(1,4)*s.log(R(1,2))/s.log(2),force=True),-R(1,4))
check('complemented derivative',D.diff(q),(q-p)/(q*(1-q)))
check('loss at truth',D.subs(q,p))
check('zero boundary',s.limit(D,p,0,dir='+'),s.log(-1/(q-1)))
check('unit boundary',s.limit(D,p,1,dir='-'),s.log(1/q))
check('single event interior optimum fails',(p*s.log(p/q)).diff(q).subs(q,p),-1)
X=s.Matrix([[1,0,0],[1,1,2],[1,2,4]])
check('log design null vector',(X*s.Matrix([0,2,-1])).norm())
check('full log design determinant',s.Matrix([[1,0,0],[1,1,2],[1,2,5]]).det(),1)
check('unconstrained power response',2*3**2,18)

payload = dict(problem_id='power-law-modeling-cancer-nalpone0165049', tool='SymPy', verified=True,
               source_sha256='8a7d6b7b9d03ff42a8e0d51b93b2f07ad36210f375b1834350db4864cdc70113', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
