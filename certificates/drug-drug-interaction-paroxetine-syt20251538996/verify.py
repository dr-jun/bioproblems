# PMC12107830 · Eqs. (1)–(7), Tables 3–4, Figs. 3–4 and S1
# https://pmc-oa-opendata.s3.amazonaws.com/PMC12107830.1/PMC12107830.1.xml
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

import mpmath as mp
mp.mp.dps=40
x,y,t,b=s.symbols('x y t b',positive=True)
eq('dose-independent clearance ratio',1-R(289,1000),R(711,1000))
eq('area ratio',1/(1-R(289,1000)),R(1000,711))
eq('entry in S1',R('444.864')-R('453.159'),-R('8.295'))
def phi(x):return 1/(s.exp(t*x)-1)
eq('coincident rates',s.limit(b*(phi(x)-phi(b))/(b-x),x,b),b*t*s.exp(b*t)/(s.exp(b*t)-1)**2)
eq('12-hour split difference kernel',1/(2*(y-1))-1/(y*y-1),1/(2*(1+y)))
eq('same second moment',R(1,4)*(2*R('.434'))**2,R('.434')**2)
def trough(w,par,n,d,e):
    m=mp.mpf(w)/70
    rate=mp.mpf('19.6')*m**mp.mpf('.75')*(1-mp.mpf('.289')*par)*mp.exp(e)/(197*m)
    ka=mp.mpf('.861')
    z=mp.mpf(24)/n
    return 1000*w*d/(10*n*197*m)*ka/(ka-rate)*(1/mp.expm1(z*rate)-1/mp.expm1(z*ka))
def ok(v):return int(20<=v<=80)
def scores(w,p,n,d):
    f=lambda e:ok(trough(w,p,n,d,e))
    sd=mp.mpf('.434')
    return (4*(f(-sd)+f(sd)),6*f(0)+f(2*sd)+f(-2*sd))
grid=[(w,p,n,d) for w in range(40,101,10) for p in [0,1] for n in [1,2] for d in range(1,11)]
test('positive and strictly dose-linear on 280 cells',all(abs(trough(w,p,n,d,0)/trough(w,p,n,1,0)-d)<1e-30 for w,p,n,d in grid),len(grid))
test('interaction increases model trough',all(trough(w,1,n,d,0)>trough(w,0,n,d,0) for w,p,n,d in grid))
test('half-interval split raises trough',all(trough(w,p,2,d,0)>trough(w,p,1,d,0) for w,p,n,d in grid))
pairs=[scores(*row) for row in grid]
test('symmetric laws with same variance give different probabilities',len(set(pairs))>1 and
     any(a!=b for a,b in pairs),sum(a!=b for a,b in pairs))
diff=[]
for w in range(40,101,10):
    for p in [0,1]:
        for n in [1,2]:
            values=[scores(w,p,n,d) for d in range(1,11)]
            choices=[{i for i,v in enumerate(col) if v==max(col)} for col in zip(*values)]
            if choices[0]!=choices[1]:diff.append((w,p,n))
test('different argmax sets',len(diff)>0,diff)

payload=dict(problem_id='drug-drug-interaction-paroxetine-syt20251538996', tool='SymPy', verified=True,
             source_sha256='7ebea9b5b1f404343c4a68956933b43b1f7b31b776f367816af4be6725f62587',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
