# arXiv:1701.01225v1 · Two-state heading model, corr_francois, corr_params and inequalities · https://arxiv.org/abs/1701.01225v1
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

a,b,u,v,q,z=s.symbols("a b u v q z",positive=True)
T=u+v+a+b
D=u*v+u*b+v*a
M=(b*u+a*v)/(a+b)
def P(x): return x*x-T*x+D
check("same discriminants",T*T-4*D,(u-v+a-b)**2+4*a*b)
check("lower test",P(v),b*(u-v))
check("upper test",P(u),-a*(u-v))
check("mean test",P(M),-a*b*(u-v)**2/(a+b)**2)
slow=(T-q)/2
c=-((u-v)*(a-b)+(a+b)*(a+b-q))/(2*q*(a+b))
check("initial slope",slow+q*c,M)
A=s.Matrix([[u+a,-b],[-a,v+b]])
check("resolvent",(s.ones(1,2)*(z*s.eye(2)+A).inv()*s.Matrix([b,a]))[0]/(a+b),(z+T-M)/P(-z))
check("equal diffusivities",c.subs({v:u,q:a+b}))

payload = dict(problem_id='contact-enhancement-locomotion-spreadi-170101225', tool='SymPy', verified=True,
               source_sha256='e25281a195419f93309d83823f4a5c67200853610670771121e4be55ee0db900', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
