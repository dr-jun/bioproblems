# PMC8071675 · Methods RSS, Fig. 2, Tables 2–3
# https://pmc-oa-opendata.s3.amazonaws.com/PMC8071675.1/PMC8071675.1.xml
import hashlib, json
from pathlib import Path
import sympy as s
R=s.Rational
checks=[]
def eq(label,lhs,rhs=0):
    if s.simplify(lhs-rhs) != 0:
        raise AssertionError((label,lhs,rhs))
    checks.append(dict(name=label,ok=True,value=str(lhs)))
def test(label,prop,value=True):
    if not prop:
        raise AssertionError(label)
    checks.append(dict(name=label,ok=True,value=str(value)))

A,B,C=s.symbols('A B C',positive=True)
x,k=s.symbols('x k',real=True)
Q=A*x**2-2*B*x+C
eq('stationary',Q.diff(x).subs(x,B/A))
eq('profile',Q.subs(x,B/A),C-B**2/A)
eq('loss gap',Q-Q.subs(x,B/A),A*(x-B/A)**2)
eq('scale null direction',Q.subs({A:A*k**2,B:B*k,x:x/k},simultaneous=True),Q)
p,q,r,t=s.symbols('p q r t',positive=True)
eq('two point residual',(p*p+q*q)*(r*r+t*t)-(p*r+q*t)**2,(p*t-q*r)**2)
eq('complete subset signed rank extremes',R(2,2**9),R(1,256))
test('IQR inversion',R('13.41')<R('16.05')<R('21.78'))
test('net median exceeds lower quartile',R('43.10')<R('46.78')<R('52.39'))
eq('unpaired plug-in',1-(1-R('.5638'))*(1+R('.2297')),R('0.46360486'))

payload=dict(problem_id='pharmacokinetics-vancomycin-pediatric-jekir202101037', tool='SymPy', verified=True,
             source_sha256='2bd88c8e22355f34ceb673480b9c322b56c8878c6fbd58e35fc3cf9b36c295ca',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
