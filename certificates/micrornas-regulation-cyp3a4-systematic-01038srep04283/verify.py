# PMC3942699 · Results, A mathematical model for miRNA function, displayed formula m1, Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3942699/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,b,x,y,z,u,v=s.symbols('a b x y z u v',positive=True)
e=lambda c:1/(a+b*c)
check('derivative',s.diff(e(x),x),-b*e(x)**2)
check('second derivative',s.diff(e(x),x,2),2*b*b*e(x)**3)
check('slope',(1/e(y)-1/e(x))/(y-x),b)
check('intercept',(y/e(x)-x/e(y))/(y-x),a)
check('collinearity',(1/e(z)-1/e(x))*(y-x)-(1/e(y)-1/e(x))*(z-x))
check('raw-vs-reciprocal',e(y)-e(x),b*(x-y)*e(x)*e(y))
check('baseline shift',(a+b*x)+u*x,a+(b+u)*x)
check('equal input degeneracy',(a+b*x)+u*x-(b+u)*x,a)
check('inverse measurement',1/(v/u),u/v)

payload = dict(problem_id='micrornas-regulation-cyp3a4-systematic-01038srep04283', tool='SymPy', verified=True,
               source_sha256='4012599da7ec99ad90a81b04e37efc66963e1ea84d6ed8074c63a57aaa313e31', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
