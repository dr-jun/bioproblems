# PMC12717186, Eqs. 2–9, Fig. 2 and Tables 1 and 2
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

t,y=sy.symbols('t y')
h=1+y*y
k=t+h*h
D=(h*k)**2+(450*t*h+45*k)**2
P=sy.expand((y*k-40*h*h)*D-400*k*(h*k)**2)
z=450*t/k+45/h
verify('elimination Eqs 2-4 Table 2',sy.cancel(P/(k*D)-y+40*h*h/k+400/(1+z*z))==0,sy.degree(P,y))
f=sy.Poly(sy.discriminant(P,y),t).exquo(sy.Poly(t**38,t)).to_field()
verify('discriminant after removing origin',f.degree()==25 and f.eval(0)!=0,f.degree())
def variations(f):
    s=[int(sy.sign(c)) for c in f.all_coeffs() if c]
    return sum(a*b<0 for a,b in zip(s,s[1:]))
A=[0,10,20,50,100,200,500,1000,2000,5000,8000,11034,11035,277090,277091,521289,521290,4414852,4414853]
b=sy.Poly(1+t,t)
roots=[]
for i,j in zip(A,A[1:]):
    a=sy.Poly((t*j*j+i*i)/10**6,t)
    n=variations(f.transform(a,b))
    assert n in (0,1) and f.eval(R(j*j,10**6))!=0
    if n:roots.append((i,j))
verify('positive folds, intervals in 0.001 A1',variations(f.shift(R(A[-1]**2,10**6)))==0 and roots==[(11034,11035),(277090,277091),(521289,521290),(4414852,4414853)],roots)
for A1,n in [(0,1),(5,1),(20,3),(400,5),(1000,3),(5000,1)]:
    I=sy.intervals(P.subs(t,A1**2),inf=0)
    verify('nonnegative simple equilibria at '+str(A1),len(I)==n and all(m==1 for _,m in I),I)
a,b,c,d,e,l=sy.symbols('a b c d e l')
J=sy.Matrix([[-1,-a,0],[-b,-1,-c],[d,-e,-1]])
verify('stability cubic',sy.expand((l*sy.eye(3)-J).det()-(l+1)**3+(a*b+c*e)*(l+1)+a*c*d)==0,1-a*b-c*e-a*c*d)

payload = dict(problem_id='dynamical-model-bcl-dependent-4154002500615w', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "7316cd41911fce7626c8788b4313fac2ffc776a64291478115e9771371a25c9f"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
