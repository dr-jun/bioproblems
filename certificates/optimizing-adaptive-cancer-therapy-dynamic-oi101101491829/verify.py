# arXiv:1812.01805 · Supplement, Bellman, HJB_TS and bang, recovery and failure boundaries · https://arxiv.org/src/1812.01805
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

p,q,b,c,a,d,D,P,Q,h,k,r=s.symbols('p q b c a d D P Q h k r')
X=p*(1-p)
Y=q*(1-q)
H=h+d+P*X*(a-(b-c)*q-d)+Q*Y*r
check('drug derivative',H.diff(d),1-P*X)
check('maximum dose gap',H-H.subs(d,D),(1-P*X)*(d-D))
check('tie',H.subs(P,1/X).diff(d))
check('logit switch derivative',-(-H.diff(p)-Q*Y*k)*X-P*X.diff(p)*X*(a-(b-c)*q-d),Q*Y*k*X)
check('adjoint obstruction',(-H.diff(q)).subs({P:1/X,Q:0}),b-c)
check('back substitution',X*(1/p+1/(1-p)),1)

payload = dict(problem_id='optimizing-adaptive-cancer-therapy-dynamic-oi101101491829', tool='SymPy', verified=True,
               source_sha256='73e8d7b859ad8a150e9e193e29ec35dbebd869541881ca8c837aaa4aac593bf8', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
