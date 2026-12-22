# PMC10628546 · Microenvironment Eqs. (7)–(9), Neumann boundary and receptor binding · https://pmc.ncbi.nlm.nih.gov/articles/PMC10628546/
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

d,h,P,B,g,v,t,x,w,K,R0=s.symbols('d h P B g v t x w K R0',positive=True)
co=1-t*(4*d/h**2+P+g)
step=x+t*(d*(w-4*x)/h**2+P*(B-x)-v-g*x)
check('Euler center/source',step,co*x+t*d*w/h**2+t*(P*B-v))
check('empty nonvascular site',step.subs({x:0,w:0,P:0}),-t*v)
check('uniform stationary drug',step.subs(w,4*x).subs(x,(P*B-v)/(P+g)),(P*B-v)/(P+g))
check('free receptor',R0-R0*x/(K+x),R0*K/(K+x))
check('uniform residual', (R0*K/(K+x)).subs(x,(P*B-v)/(P+g)),R0*K*(P+g)/(K*(P+g)+P*B-v))
check('nonnegative threshold concentrations',(x/(K+x)-w),((1-w)*x-w*K)/(K+x))
check('neighbor exchange cancellation',d*(x-w)/h**2+d*(w-x)/h**2)

payload = dict(problem_id='multiscale-modeling-drug-resistance-jcsbj202310037', tool='SymPy', verified=True,
               source_sha256='0fbd865bc146ef3840bb78e0d3659ca6554ba1d92ce3d53e65ebea2b10602a56', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
