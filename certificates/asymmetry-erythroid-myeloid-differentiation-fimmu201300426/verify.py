# PMC3851994 · Eqs. (1)–(10), Figs. 2, 8–10 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3851994/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

t,u,v,h,x,y,k,c,b=s.symbols('t u v h x y k c b',positive=True)
A=h*(1-u/v)
check('intersection', (h*t/u-h*t/v).subs(t,u),A)
check('rise deficit',A-h*t/u+h*t/v,h*(u-t)*(v-u)/(u*v))
check('fall deficit',A-h+h*t/v,h*(t-u)/v)
check('area',s.integrate(h*t/u-h*t/v,(t,0,u))+s.integrate(h-h*t/v,(t,u,v)),h*(v-u)/2)
check('simultaneous',A.subs(u,v))
check('unequal signal slopes',s.diff(t*s.exp(-t/u)/u**2,t).subs(t,u))
check('pulse area',s.integrate(t*s.exp(-t/u)/u**2,(t,0,s.oo)),1)
F=lambda x,y,u:c*u*x**4/(k**4+x**4)+b*k**4/(k**4+y**4)-x
check('diagonal drift',F(x,x,u)-F(x,x,v),c*(u-v)*x**4/(k**4+x**4))
check('transverse derivative',s.diff(F(x,y,u),x).subs(y,x)-s.diff(F(x,y,u),y).subs(y,x),4*k**4*x**3*(c*u+b)/(k**4+x**4)**2-1)

payload = dict(problem_id='asymmetry-erythroid-myeloid-differentiation-fimmu201300426', tool='SymPy', verified=True,
               source_sha256='62e202c2f110356fa0f44158b34b7febfeb67b68855a6397521da60a5abf796f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
