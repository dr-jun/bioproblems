# PMC10718298 · Eqs. (1)–(12), Fig. 1 and Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10718298/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

p,q,x,y,z,u,v,g,k,a,b,f,r,m,d,e=s.symbols('p q x y z u v g k a b f r m d e',positive=True)
check('unmatched influx',p*(y/q-x)+p*(z-y/q),p*(z-x))
check('closed exchange',p*(y/q-x)+p*(x-y/q))
check('oral flow',-(k+g)*u+g*u-(a+b)*v+k*u+a*v,-b*v)
check('eventual oral input',k/(k+g)+g/(k+g)*a/(a+b),1-g*b/((k+g)*(a+b)))
check('filtrate cancellation',m*f/(r+f)+q*x-d*f-m*f/(r+f),q*x-d*f)
check('filtrate slope',s.diff(d*f+m*f/(r+f),f),d+m*r/(r+f)**2)
check('renal polynomial',(d*f+m*f/(r+f)-q*x)*(r+f),d*f**2+(d*r+m-q*x)*f-q*x*r)
check('lung export',q*(x-y/a)-p*y/b,q*x-(q/a+p/b)*y)
check('endpoint decay',-(s.log(x*s.exp(-e*g))-s.log(x))/g,e)
check('half time',s.exp(-e*s.log(2)/e),R(1,2))

payload = dict(problem_id='exploring-route-specific-pharmacokinet-101289ehp11969', tool='SymPy', verified=True,
               source_sha256='7bdd9aef31392e5fb808827f736b7b259d3539f784bfc0150c580d41e8d699f1', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
