# PMC8738626 · Seven scenarios, 30-year restricted mean, Discussion exponential fit · https://pmc.ncbi.nlm.nih.gov/articles/PMC8738626/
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

p,y,z,u,v,t=s.symbols("p y z u v t",positive=True)
N=p*(1-u)+(1-p)*(1-v)
D=p*(1-u)/y+(1-p)*(1-v)/z
M=p/y+(1-p)/z
check("lifetime contrast",N*M-D,p*(1-p)*(z-y)*(u-v)/(y*z))
check("initial contrast",(p*y+(1-p)*z)*D-N,p*(1-p)*(z-y)*((1-u)/y-(1-v)/z))
S=p*s.exp(-y*t)+(1-p)*s.exp(-z*t)
check("hazard gradient",(-S.diff(t)/S).diff(t)*S**2,-p*(1-p)*(y-z)**2*s.exp(-(y+z)*t))
check("end survival",-s.diff(D.subs({u:s.exp(-y*t),v:s.exp(-z*t)}),t)+S)
check("example limiting rate",(N/D).subs({p:R(1,2),y:1,z:2,u:R(1,2),v:R(1,4)}),R(10,7))
check("example mean",M.subs({p:R(1,2),y:1,z:2}),R(3,4))

payload = dict(problem_id='biased-survival-predictions-when-4027302101082x', tool='SymPy', verified=True,
               source_sha256='ad990a545011d3e01d77efe0d195a7f0d451100fa5a8ad8e59062c8c262e2a61', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
