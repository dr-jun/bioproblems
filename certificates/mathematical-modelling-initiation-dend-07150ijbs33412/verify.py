# PMC6643141 · Mathematical model and Model parameters, Eqs 1–5 · https://pmc-oa-opendata.s3.amazonaws.com/PMC6643141.1/PMC6643141.1.xml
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

x,y,r,d,k,u,a=s.symbols('x y r d k u a',positive=True)
check("printed cap drift",(1-r)*x*(d*y/x)-d*y,-r*d*y)
check("balanced flux",(1-r)*x*(d*y/((1-r)*x))-d*y)
check("two readings at x=xstar=1",1*1-s.Min(1*R(1,2),1)*1,R(1,2))
check("weighted balance",(1-r)*(u-k*x)+(1-r)*k*x-d*y,(1-r)*u-d*y)
t,h,L,q=s.symbols("t h L q",positive=True)
z=L/(1+q*s.exp(-a*t**2/(2*h)))
check("ramp logistic",s.diff(z,t)-a*t/h*z*(L-z)/L)

payload = dict(problem_id='mathematical-modelling-initiation-dend-07150ijbs33412', tool='SymPy', verified=True,
               source_sha256='e9501ee0bba61354a3919d6cd7475fdeff0b8acfd9139e06418f60647f581303', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
