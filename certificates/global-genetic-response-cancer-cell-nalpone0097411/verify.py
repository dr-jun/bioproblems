# PMC4022610 · Eq. 1, Fig. 1, Methods and expression grouping · https://pmc.ncbi.nlm.nih.gov/articles/PMC4022610/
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

def rms2(x):
    m=sum(x)/s.Integer(len(x))
    return sum((z-m)**2 for z in x)/len(x)
x=[s.Integer(2+(j%2)) for j in range(18)]
u=[5-z for z in x]
check('18-point variance',rms2(x),R(1,4))
check('unchanged under reversal',rms2(u),rms2(x))
check('identical traces, group',rms2(x+x),R(1,4))
check('opposite group mean',rms2([(a+b)/2 for a,b in zip(x,u)]))
check('cross correlation',(sum((z-R(5,2))*(w-R(5,2)) for z,w in zip(x,u))/18)/rms2(x),-1)
check('pairwise-distance expansion',sum((a-b)**2 for a in x for b in x)/(2*18**2),rms2(x))
check('permuted time series',rms2(sorted(x)),rms2(x))
check('constant profile variance',rms2([2]*18))
check('sum of centered values',sum(x)-18*R(5,2))
d=s.symbols('d',real=True)
check('group separation',rms2([z+d for z in x]),rms2(x))

payload = dict(problem_id='global-genetic-response-cancer-cell-nalpone0097411', tool='SymPy', verified=True,
               source_sha256='8ea07508950287849349a5827746fa3c6f66b276d9c9cbb5ee77caff85a91a11', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
