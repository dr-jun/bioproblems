# PMC3914444 · Equations (1)–(5), Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3914444/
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

x,p,u,v=s.symbols('x p u v',positive=True)
f=s.Function('f')(x,p)
sx=x*f.diff(x)/f
sp=p*f.diff(p)/f
check('weighted cross effects',p*sx.diff(p),x*sp.diff(x))
check('unweighted discrepancy',sx.diff(p)-sp.diff(x),(x-p)*s.log(f).diff(x,p))
g=x+p
check('Eq5 additive example',(x/g).diff(p).subs({x:1,p:2}),-R(1,9))
check('other side',(p/g).diff(x).subs({x:1,p:2}),-R(2,9))
A,B,C,D=s.symbols('A B C D',positive=True)
check('mixed forward differences',(D-C)-(B-A),(D-B)-(C-A))
check('cross ratio identity',D/C/(B/A),D/B/(C/A))
check('finite relative change counterexample',R(1,4)-R(1,3),-R(1,12))
check('other finite relative change',2*(R(1,4)-R(1,3)),-R(1,6))

payload = dict(problem_id='customizing-therapeutic-response-signa-9fonc201400013', tool='SymPy', verified=True,
               source_sha256='debf726a4ae8669b3ff90fda3b73c76328a7c25c4015c44c5c764bd539208e98', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
