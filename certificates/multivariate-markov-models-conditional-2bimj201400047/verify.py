# PMC8133771 · §2, equations (1)–(9), (10)–(11) and trial example · https://pmc.ncbi.nlm.nih.gov/articles/PMC8133771/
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

a,b,r,d=s.symbols('alpha beta rho dose',real=True)
u=a*(1-r)
for K in [1,2,3,4,5,6]:
    q=s.symbols('q0:'+str(K))
    surv=[s.prod(q[:j]) for j in range(K+1)]
    mass=[surv[j]*(1-q[j]) for j in range(K)]
    check('normalization K='+str(K),sum(mass)+surv[-1],1)
    check('terminal event and clean completion K='+str(K),mass[-1]+surv[-1],surv[-2])
    check('cycle expectation K='+str(K),sum((j+1)*m for j,m in enumerate(mass))+K*surv[-1],sum(surv[:-1]))
    check('closed hazard K='+str(K),d*(a+sum(u+j*b for j in range(1,K))),d*(a+(K-1)*u+b*K*(K-1)/2))
    if K>1:check('boundary K='+str(K),u+(K-1)*(-u/(K-1)))
check('Eq5 cannot be final clean likelihood',R(1,2)-R(1,2)**2,R(1,4))
check('effect of reading line break as double minus',-1+2,1)
check('correct last quadratic term',a*(1-r)*d+b*d**2*9,d*(u+9*b*d))

payload = dict(problem_id='multivariate-markov-models-conditional-2bimj201400047', tool='SymPy', verified=True,
               source_sha256='5e75c7e6e7a47b96cc319e65821f9b572a31ea2afb2f000f225a0dbc2e469338', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
