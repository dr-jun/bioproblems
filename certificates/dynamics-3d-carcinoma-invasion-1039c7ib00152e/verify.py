# PMC6004317 · Eqs. (1), (2), (4)–(6), cell tracking and Brownian dynamics model
# https://pmc-oa-opendata.s3.amazonaws.com/PMC6004317.1/PMC6004317.1.xml
import hashlib, json
from pathlib import Path
import sympy as s
R=s.Rational
checks=[]
def eq(label,lhs,rhs=0):
    if s.simplify(lhs-rhs) != 0:
        raise AssertionError((label,lhs,rhs))
    checks.append(dict(name=label,ok=True,value=str(lhs)))
def test(label,prop,value=True):
    if not prop:
        raise AssertionError(label)
    checks.append(dict(name=label,ok=True,value=str(value)))

P,S,t,h,n=s.symbols('P S t h n',positive=True)
def f(t):return n*S**2*P*(t-P*(1-s.exp(-t/P)))
eq('zero',f(0))
eq('short lag leading coefficient',s.limit(f(t)/t**2,t,0),n*S**2/2)
eq('long lag slope',s.limit(f(t)/t,t,s.oo),n*S**2*P)
eq('convexity',s.diff(f(t),t,2),n*S**2*s.exp(-t/P))
r=s.exp(-h/P)
def diff(i):return f((i+2)*h)-2*f((i+1)*h)+f(i*h)
eq('first second difference',diff(0),n*S**2*P**2*(1-r)**2)
eq('decaying sequence',diff(1),r*diff(0))
eq('recovered persistence',-h/s.log(r),P)
eq('recovered speed squared',diff(0)/(n*P**2*(1-r)**2),S**2)
eq('Gaussian half maximum',s.exp(-(s.sqrt(2*s.log(2))*S)**2/(2*S**2)),R(1,2))
eq('uniform angular SD',s.integrate((t-90)**2/180,(t,0,180)),180**2/12)
eq('same mobility, second parameter pair',(S/2)**2*(4*P),S**2*P)
eq('zero motion limit',f(t).subs(S,0))
for name,steps in [('balanced',[-1,1]),('unidirectional',[2,1]),('reverse',[-3,-1])]:
    v=R(sum(steps),sum(map(abs,steps)))
    test(name,-1<=v<=1,v)

payload=dict(problem_id='dynamics-3d-carcinoma-invasion-1039c7ib00152e', tool='SymPy', verified=True,
             source_sha256='aecfa82e6b0dd49504dfd4100a087a0443798ad7e73201f0ba82ad8076b5077c',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
