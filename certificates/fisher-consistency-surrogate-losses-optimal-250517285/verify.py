# arXiv:2505.17285v1 · Assumptions I–V, DTR Fisher Consistency, product ψ, N1–N2, F1–F2, paragraph following Necessary conditions · https://arxiv.org/abs/2505.17285v1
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

a,b,d,e,p,q,r,t=s.symbols('a b d e p q r t',positive=True)
# Three score types. Predictions are 1, 2, 2.
values=s.Matrix([[1,1],[0,2],[1,0]])*s.Matrix([p,q])
check('regular score gap',values[0]-values[1],p-q)
check('exception relative to regular one',values[0]-values[2],q)
check('exception relative to regular two',values[1]-values[2],2*q-p)
check('boundary tie with wrong prediction',values[0].subs(q,0),values[2].subs(q,0))
check('positive unique maximum margin when p>q',(values[0]-values[1]).subs(p,q+d),d)
check('positive unique maximum margin when q>p',(values[1]-values[2]).subs(q,p+d),p+2*d)
check('continuation regret first choice',(a+b)-(r+t),(a-r)+(b-t))
check('continuation regret second choice',2*b-2*t,2*(b-t))
check('exception gap if first optimal',a+b-r,b+(a-r))
check('exception gap if second optimal',2*b-r,b+(b-a)+(a-r))
# A later support with equal true max but unequal surrogate heights.
scale=(1+(a+d)/a)/2
check('strictly improved actual maximum',scale-1,d/(2*a))
check('strictly worse weighted maximum',a+d-a*scale,d/2)
check('downweighting a predicted coordinate',p*r+q*t-((p-e)*r+q*t),r*e)

payload = dict(problem_id='fisher-consistency-surrogate-losses-optimal-250517285', tool='SymPy', verified=True,
               source_sha256='e627ace086b984e17dcc10fa8c10c8701a7aef3136718f7440e2a4e7b1b038f4', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
