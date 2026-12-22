# PMC9004764 · Eqs. (1)–(9), Model identifiability, Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9004764/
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

t,d,k,g,S,N,r,K=s.symbols('t d k g S N r K',positive=True)
E=k*t-(k+g)*d*(1-s.exp(-t/d))
L=-g*t+(k+g)*t**2/(2*d)
A=k*t-(k+g)*d/2
I=k*t
for label,H,rate in [('exp',E,k-(k+g)*s.exp(-t/d)),('early',L,-g+(k+g)*t/d),('late',A,k),('instant',I,k)]:
    check(label+' hazard',s.diff(H,t),rate)
    Y=S*s.exp(-H)
    check(label+' trajectory',s.diff(Y,t)+Y*rate)
    if label!='late':
        check(label+' start',Y.subs(t,0),S)
check('continuity',(L-A).subs(t,d))
check('matching slopes',s.diff(L-A,t).subs(t,d))
check('early delay peak',s.diff(L,t).subs(t,g*d/(k+g)))
check('exp delayed peak',s.diff(E,t).subs(t,d*s.log((k+g)/k)))
check('vanishing exp delay',s.limit(E,d,0,dir='+'),I)
check('vanishing linear delay',s.limit(A,d,0,dir='+'),I)
Y=s.Function('Y')(t)
R0=s.Function('R0')(t)
U=1/R0
check('reciprocal linear equation',s.diff(U,t).subs(s.diff(R0,t),r*R0*(1-(Y+R0)/K))+r*(1-Y/K)*U,r/K)
check('pre-arrest log-slope of sensitive mass',s.diff(t*g-(k+g)*t**2/(2*d),t,2),-(k+g)/d)

payload = dict(problem_id='quantification-long-term-doxorubicin-nalpcbi1009104', tool='SymPy', verified=True,
               source_sha256='9d82eba3e91bfc6fd5e4c2ce4a2f90086fa4bc31b9aed944487d0acb7c692502', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
