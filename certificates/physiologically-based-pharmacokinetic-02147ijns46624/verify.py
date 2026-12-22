# PMC3771750 · Eqs. [1]–[4], Fig. 4A and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC3771750/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,b,c,u,v,h,x,y,z,t,P,Q,M,N=s.symbols('a b c u v h x y z t P Q M N',positive=True)
k=lambda d:a*d**2+b*d+c
check('ionic shares',sum(h*m/(x+y+z) for m in (x,y,z)),h)
check('two compartment mass',(P*y-Q*x)+(Q*x-P*y))
check('uptake secant',(k(v)-k(u))/(v-u),a*(v+u)+b)
check('two diameters MPS determinant',s.det(s.Matrix([[x*x,x],[y*y,y]])),x*y*(x-y))
check('three sizes',s.det(s.Matrix([[1,u,u*u],[1,v,v*v],[1,z,z*z]])),(v-u)*(z-u)*(z-v))
check('two size ambiguity',(k(t)+h*(t-15)*(t-150)-k(t)).subs(t,80),-4550*h)
check('two size left',(h*(t-15)*(t-150)).subs(t,15))
check('two size right',(h*(t-15)*(t-150)).subs(t,150))
check('derivative',s.diff(k(t),t),2*a*t+b)
check('exposure factor invariance',N*((a/N)*u**2+(b/N)*u),k(u)-c)

payload = dict(problem_id='physiologically-based-pharmacokinetic-02147ijns46624', tool='SymPy', verified=True,
               source_sha256='3d5f014aa9ca7da92cbf7a5bb658b97729da088bc7406eeaf71ff1a62a6b8e02', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
