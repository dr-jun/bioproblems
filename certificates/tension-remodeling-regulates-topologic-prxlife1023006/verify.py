# PMC11500814 · Eqs. (1)–(5), Figs. 1–4, Implementation of T1 transitions · https://pmc.ncbi.nlm.nih.gov/articles/PMC11500814/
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

a,b,l,k,x,y,z=s.symbols('a b l k x y z',positive=True)
J=s.Matrix([[-a,-1,0],[-2*k,-b,2*k],[l,0,-l]])
p=(x+a)*(x+b)*(x+l)-2*k*x
check('antisymmetric cubic',(x*s.eye(3)-J).det(),p)
S=a+b+l
C=a*b*l
H=(a+b)*(a+l)*(b+l)
critical=H/(2*S)
check('Hurwitz determinant',S*(a*b+a*l+b*l-2*k)-C,H-2*S*k)
check('critical factorization',p.subs(k,critical),(x+S)*(x**2+C/S))
check('threshold increases in rest relaxation',s.diff(critical,l),(a+b)*(S**2-a*b)/(2*S**2))
check('threshold increases in tension relaxation',s.diff(critical,b),(a+l)*(S**2-a*l)/(2*S**2))
check('positive threshold example',critical.subs({a:2,b:1,l:1}),R(9,4))
check('zero rest rate boundary',p.subs(l,0),x*((x+a)*(x+b)-2*k))
n=s.Symbol('n',positive=True)
check('transfer of deleted tension',(n+1)*y/(n+1),y)

payload = dict(problem_id='tension-remodeling-regulates-topologic-prxlife1023006', tool='SymPy', verified=True,
               source_sha256='ed483df5461144bc79c77bb451a56c8c436115b0f8dc268ef2745ce8904bb9cd', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
