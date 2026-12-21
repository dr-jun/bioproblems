# PMC6838387 · Mathematical model for personalized adaptive xenograft treatment, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6838387/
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

x,y,u,v,a,b,p,q,n,K,g,h,d=s.symbols('x y u v a b p q n K g h d')
F=u*x-a*x+b*y
G=v*y+a*x-b*y
check('total slope',F+G,u*x+v*y)
check('sensitive fraction derivative',(F*(x+y)-x*(F+G))/(x+y)**2,(u-v)*x*y/(x+y)**2+(b*y-a*x)/(x+y))
check('rank of transition observations',s.Matrix([[x,-y],[p,-q]]).det(),p*y-q*x)
check('first-order contrast at equal growth',(g*(1-n/K)-d)-h*(1-n/K),(g-h)*(1-n/K)-d)
check('residual hidden change',(a+q*y)*x-(b+q*x)*y,a*x-b*y)

payload = dict(problem_id='leveraging-transcriptional-dynamics-im-ebiom201909023', tool='SymPy', verified=True,
               source_sha256='bde5e7aac9cad14446686810449af853abb7d697a07813d1aae5c71af717a3ab', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
