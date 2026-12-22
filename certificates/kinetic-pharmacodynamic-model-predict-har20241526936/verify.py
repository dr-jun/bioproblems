# PMC11746908 · K-PD structural model, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11746908/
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

i,k,e,d,x,y,b,t,r,A,m=s.symbols('i k e d x y B t r A m', positive=True)
F=lambda u:i-k*(1+e*u/(u+d))*b
check("threshold",F(x)*(x+d),(i-k*b)*d-(k*b*(1+e)-i)*x)
check("ordered forcing",F(x)-F(y),k*b*e*d*(y-x)/((x+d)*(y+d)))
check("slope",s.diff(F(x),x),-k*b*e*d/(d+x)**2)
u=A*s.exp(-r*t)
I=k*t+k*e/(r*m)*s.log((A**m+d)/(u**m+d))
check("log integrating factor",s.diff(I,t),k*(1+e*u**m/(d+u**m)))
check("origin",I.subs(t,0))
lo=(R('4.14')-R('.007')*10)
hi=R('.007')*10*(1+R('389.7'))-R('4.14')
check("lower slack",lo,R('4.07'))
check("upper slack",hi,R('23.209'))
check("critical powered ratio",lo/hi,R(4070,23209))
med=[160,155,139,133,119,96,251,230,225,217]
lower=[113,109,95,89,75,55,211,190,183,178]
upper=[219,210,196,189,171,146,302,281,275,267]
check("pairwise overlaps Table 3", sum(max(lower[j],lower[l])<=min(upper[j],upper[l]) for j in range(10) for l in range(j)),33)

payload = dict(problem_id='kinetic-pharmacodynamic-model-predict-har20241526936', tool='SymPy', verified=True,
               source_sha256='308f0593761057436ce50b864af102edb124bdbf0b3c9d5a754649940781127b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
