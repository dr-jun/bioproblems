# PMC9999042 · Sections 2.2–3, Eqs. 9–20 and Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9999042/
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

i,t,a,b,x,y,z,w,d=s.symbols('I time a b x y z w d')
P=-i**2+40*i-14*t**2+170*t+2*i*t-392
Q=-3*i**2+200*i-6*t*t+180*t+30*t*i-1400
check('PDT completion',R(11129,13)-P,(i-t-20)**2+13*(t-R(105,13))**2)
check('PDT hessian',s.hessian(P,(i,t)).det(),52)
check('PTT hessian',s.hessian(Q,(i,t)).det(),-828)
check('PTT stationary x',Q.diff(i).subs({i:-R(650,69),t:-R(590,69)}))
check('PTT stationary t',Q.diff(t).subs({i:-R(650,69),t:-R(590,69)}))
check('total probability',d+a*x+b*y-(d+a*z+b*w),a*(x-z)+b*(y-w))
check('repeated subscript',a*x+b*y-a*z-b*y-(a*(x-z)+b*(y-w)),b*(w-y))
check('independence',d+a*x+(1-d-a)*x,d+(1-d)*x)
check('printed counterexample',(a*x+b*y-a*z-b*y).subs({a:0,b:1,y:R(1,2)}))
check('true gain',(a*(x-z)+b*(y-w)).subs({a:0,b:1,y:R(1,2),w:R(1,4)}),R(1,4))

payload = dict(problem_id='predictive-model-personalization-nanot-onc20221037419', tool='SymPy', verified=True,
               source_sha256='fb18fc5de8f75024d03e9d5b9aaa40a0ba818487a7bf9e8d3d24cc3fd166ad65', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
