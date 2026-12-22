# PMC5653659 · Methods, Eq 1–3, stochastic differentiation model and perturbations · https://pmc-oa-opendata.s3.amazonaws.com/PMC5653659.1/PMC5653659.1.xml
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

x,e,k,b,z,d=s.symbols('x e k b z d')
H=lambda t:16*t**4/(1+16*t**4)
f=lambda x,e:H(x)/2+b*(1-H(e))-k*x
check('symmetric drift',f(x,x).subs({b:R(1,2),k:1}),R(1,2)-x)
check('antisymmetric slope',(f(x,e).diff(x)-f(x,e).diff(e)).subs({x:R(1,2),e:R(1,2),b:R(1,2),k:1}),1)
check('equilibrium sum',f(x,e).subs(b,R(1,2))+f(e,x).subs(b,R(1,2)),1-k*(x+e))
r=f((1+z)/2,(1-z)/2).subs({b:R(1,2),k:1})
num,den=s.fraction(s.factor(r))
check('root polynomial',r,-z*(z**8-4*z**6+8*z**4-4)/(2*((1+z)**4+1)*((1-z)**4+1)))
check('discrete common',1-R(1,20),R(19,20))
check('discrete difference',1+R(1,20),R(21,20))
check('variance',2*d*R(1,20),d/10)
check('mean sensitivity',f(x,e).diff(b),1-H(e))

payload = dict(problem_id='dynamics-lineage-commitment-revealed-single-oi101101068288', tool='SymPy', verified=True,
               source_sha256='9ff35c917f2c569d1d4d1d7adef533b082c03cd25b7e69f69707c5db6991b220', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
