# PMC11367615 · Eqs. (1)–(7), Simulation Conditions, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11367615/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

t,a,g,R0,d,p,k=s.symbols('t a g R0 d p k',positive=True)
H=R0*(1-s.exp(-g*t))/g
check('pulse',s.diff(H,t)+g*H,R0)
check('zero decay',s.limit(H,g,0),R0*t)
check('post exposure',s.diff(H.subs(t,d/R0)*s.exp(-g*t),t)+g*H.subs(t,d/R0)*s.exp(-g*t))
check('instantaneous limit',s.limit(H.subs(t,d/R0),R0,s.oo),d)
x=s.symbols('x:10')
J=[a*x[i]-k*p*x[i+1] for i in range(9)]
rhs=[u-v-d*z for u,v,z in zip([0]+J,J+[0],x)]
check('closed chain',sum(rhs),-d*sum(x))
check('normalized conservation',sum((v*sum(x)-z*sum(rhs)) for v,z in zip(rhs,x)))
check('common loss cancels',s.diff((rhs[5]*sum(x)-x[5]*sum(rhs))/sum(x)**2,d))
check('observable log ratio',s.log(s.exp(-d*t))/t,-d)
check('end leakage if all interior',sum(rhs)-a*x[-1]-k*p*x[0]+d*sum(x),-a*x[-1]-k*p*x[0])

payload = dict(problem_id='use-survival-dose-rate-93258241279906', tool='SymPy', verified=True,
               source_sha256='39a23ed462c524f5c818fce8d1cd668d65ee53ac99f4dd6041d27776a9426cd6', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
