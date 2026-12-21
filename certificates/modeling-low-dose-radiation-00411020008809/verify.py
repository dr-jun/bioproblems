# PMC7902600 · Eqs. 1–12, healthy and initiated stem cell compartments · https://pmc.ncbi.nlm.nih.gov/articles/PMC7902600/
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

x,v,m,a,b,t=s.symbols('x v m a b t',positive=True)
H=s.exp(-(1+m)*x)
I=s.exp(-x)-H
check('total survival',H+I,s.exp(-x))
check('initiated ODE',s.diff(I,x),m*H-I)
check('stationarity factor',s.diff(I,x)/H,1+m-s.exp(m*x))
check('peak sign curvature',(s.diff(I,x,2)/H).expand().simplify().expand(),s.exp(m*x)-(1+m)**2)
check('integrated hazard',s.integrate(a*v+2*b*v*v*t,(t,0,x/v)),a*x+b*x*x)

payload = dict(problem_id='modeling-low-dose-radiation-00411020008809', tool='SymPy', verified=True,
               source_sha256='94f8cab39841436e2f652c083d75dc1274ecbbb0f61f036ece45ad2bb0e40af9', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
