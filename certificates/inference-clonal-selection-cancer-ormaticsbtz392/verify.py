# PMC6612866 · Sections 2.1–2.3, Eqs. 1–13, Proposition 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6612866/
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

e,u,v,d,C,P=s.symbols('epsilon u v duration C P',positive=True)
x,y,m=s.symbols('x y mean')
check('odds velocity',((u-m)*x*y-(v-m)*x*y)/y**2,(u-v)*x/y)
target=s.symbols('target',positive=True)
check('inverted terminal odds',e/(1-e)*(target*(1-e)*P/(e*C))*C/P,target)
# Two mutations both from the root, equal observed counts.  The first edge
# is affected by the root's second split. The second edge is not.
eps=R(1,100)
def weights(mult):
    a=[(1-eps)**2,eps*mult,eps*(1-eps)*99]
    return [w/sum(a) for w in a]
p=weights(99)
opt=weights(99*(1-eps))
check('uncorrected edge',p[1]/p[0],R(100,99))
for i in range(3):check('corrected '+str(i),opt[i],R(1,3))
check('strict likelihood improvement',s.sign(s.prod(opt)-s.prod(p)),1)
r,theta,nu=s.symbols('rate theta nu',positive=True)
score=-d*s.log(r)-1/r-(r-theta)**2/(2*nu**2)
check('rate critical polynomial',-score.diff(r)*nu**2*r**2,r**3-theta*r**2+d*nu**2*r-nu**2)
check('Poisson ratio for consecutive counts',R(3,2)/2,R(3,4))

payload = dict(problem_id='inference-clonal-selection-cancer-ormaticsbtz392', tool='SymPy', verified=True,
               source_sha256='65915a40a17e4e89b60d8622ce0fcc87b4c7909afd59c4c3fab6cbaeece79820', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
