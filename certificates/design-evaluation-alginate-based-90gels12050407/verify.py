# PMC13206145 · Sect 4.8, Eq 3, Figs 8–9 · https://pmc-oa-opendata.s3.amazonaws.com/PMC13206145.1/PMC13206145.1.xml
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

a,b,c,v,L=s.symbols('a b c v L',positive=True)
check('replacement sum',100*(v*a+v*b+v*c)/L-100*v*c/L,100*v*(a+b)/L)
for label,x,y,d in [('bare',41,49,8),('CS ALG',15,34,19),('PEI ALG',16,19,3),('CS PAA',10,16,6),('PEI PAA',1,7,6)]:
 check('TB increment '+label,s.Integer(y-x),d)
t=s.symbols('t')
check('linear interpolation only',(15+19*t/3-16-3*t/3).subs(t,R(3,16)))
check('coating by outer layer day 1',s.Integer((15-16)-(10-1)),-10)
check('coating by outer layer day 4',s.Integer((34-19)-(16-7)),6)

payload = dict(problem_id='design-evaluation-alginate-based-90gels12050407', tool='SymPy', verified=True,
               source_sha256='1684aae7dd2c066850d0a35caa9cca0d95756564238bc8ab898c0ee6c858851a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
