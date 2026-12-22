# PMC10183055 · Calculation of λ, Dev and ΔDev, mechanical comparisons · https://pmc.ncbi.nlm.nih.gov/articles/PMC10183055/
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

a,b,c,d,e,f,p,x,y=s.symbols('a b c d e f p x y',positive=True)
check('relative strain',(a/b)/(c/d),a*d/(b*c))
check('isobaric scaling',(p/(x*b))/(p/(x*d)),d/b)
check('ratio aggregation',(a/b+c/d)/2-(a+c)/(b+d),(d-b)*(a*d-b*c)/(2*b*d*(b+d)))
check('bulk deviation',100*(p/y-p/x)/(p/y),100*(1-y/x))
check('strain divergence',s.diff(x**2,x)+s.diff(y**2,y),2*(x+y))
check('baseline normalization',R(25-10,10),R(3,2))

payload = dict(problem_id='deciphering-mechanics-cancer-spheroid-2adhm202201842', tool='SymPy', verified=True,
               source_sha256='a6316e1c45df3676f80863c7f4be7539ac42083b52e0b0bcd9ca44ce3edb7661', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
