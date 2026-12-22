# PMC11615953 · Eq 1 and the DA/(LV) rate, loading Eq 2 · https://pmc-oa-opendata.s3.amazonaws.com/PMC11615953.1/PMC11615953.1.xml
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

x,y,w,B,t,k,D,r,L=s.symbols('x y w B t k D r L',positive=True)
A,C,E=[B*(1-x**i) for i in (1,2,3)]
check("lag multiplier",C/A-1,x)
check("asymptote",A**2/(2*A-C),B)
check("third sample", A*(E-C),(C-A)**2)
a,b,c=[B*(1-w*x**i-(1-w)*y**i) for i in (1,2,3)]
check("mixture gap",a*(c-b)-(b-a)**2,B**2*w*(1-w)*(1-x)*(1-y)*(x-y)**2)
check("uniform sphere",D*4*s.pi*r**2/(L*(4*s.pi*r**3/3)),3*D/(L*r))
f=B*(1-s.exp(-k*t))
check("first-order law",s.diff(f,t),k*(B-f))
check("zero time",f.subs(t,0))
check("terminal",s.limit(f,t,s.oo),B)

payload = dict(problem_id='insights-burst-release-kinetics-rmaceut4c00686', tool='SymPy', verified=True,
               source_sha256='286e114045678d96fc69e8d7b050a65a5cada895bf08e61ee395b39e112a7f76', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
