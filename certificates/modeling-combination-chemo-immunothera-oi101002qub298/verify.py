# PMC12806026 · Fig. 1, Eqs. (1)–(2), (10)–(11), first moments · https://pmc.ncbi.nlm.nih.gov/articles/PMC12806026/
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

c,r,q,d,p,M=s.symbols('c r q d p M')
for n in (3,4):
    X=s.symbols('x:'+str(n))
    S=sum(X)
    printed=sum(c*(x-1)*S for x in X)
    matched=sum(c*x*(S-1) for x in X)
    check('column defect '+str(n),matched-printed,(n-1)*c*S)
    check('one cell '+str(n),(matched-printed).subs(dict(zip(X,[1]+[0]*(n-1)))),(n-1)*c)
    check('pair count '+str(n),matched,c*S*(S-1))
    check('total growth correction '+str(n),c*S**2-matched,c*S)
    for j in range(n):
        check('incoming %d/%d'%(n,j),(c*X[j]*(S-1)).subs(X[j],X[j]+1),c*(X[j]+1)*S)
I,E,N,A,k,b=s.symbols('I E N A k b')
check('I to E balance',r*(1-2*p)*I-d*I+r*E+r*p*I,(r*(1-p)-d)*I+r*E)
check('internal switching',-k*A+b*I+k*A-b*I)
check('one vs two-state population average',R(1,2)*0+R(1,2)*2,1)
check('same mean, distinct factorial moment',R(1,2)*2*(2-1)-1*(1-1),1)
check('crowding covariance correction',-c*(q+M**2-M)+c*M**2,c*(M-q))

payload = dict(problem_id='modeling-combination-chemo-immunothera-oi101002qub298', tool='SymPy', verified=True,
               source_sha256='8d9570875c6acd0e33d695c9574938a44279cc2d20853fb26e13b0d37661f79c', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
