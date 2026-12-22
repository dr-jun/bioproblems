# 2407.02771 · Model, Assumption 1, Solvability, theorem nothinglostthm and Revisiting the Pharmacokinetics model
# https://arxiv.org/src/2407.02771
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

a,b,c,t,r=s.symbols('a b c t r',positive=True)
u=1-s.exp(-t)
z=(c+b)*s.exp(-a*b*t)
w=c*s.exp(-a*b*(t-1+s.exp(-t)))
for y,label,F in [(z,'original',s.Integer(1)),(w,'forced',u)]:
    eq(label+' trajectory',s.diff(y,t)+a*b*F*y)
    eq(label+' initialization',y.subs(t,0),c+b*F.subs(t,0))
    eq(label+' coefficient',-s.diff(y,t)/(F*y),a*b)
eq('forced continuum',w.subs({a:a*r,b:b/r},simultaneous=True),w)
eq('initial rank',s.Matrix([z.subs(t,0),a*b]).jacobian([a,b]).det(),-b)
eq('continuous forcing starts at zero',u.subs(t,0))
eq('strict increase',s.diff(u,t),s.exp(-t))
m,n,k,l,V,U,Ud,x,y,da=s.symbols('m n k l V U Ud x y da',positive=True)
A=m+l
B=n+k
P=k*l
d1=-A*x+k*y+U
d2=l*x-B*y
d11=-da*x-A*d1+k*d2+Ud
eq('input-output elimination',V*(d11/V+(A+B)*d1/V+(A*B-P+da)*x/V),Ud+B*U)
h=s.symbols('h',positive=True)
eq('same transfer coefficient',(A-P/h)*B+(P/h)*(B-h),A*B-P)
eq('scaled tissue intercept',s.expand((n*t+k)*A-P).coeff(t,0),m*k)
eq('scaled central slope',s.expand((m*t+l)*B-P).coeff(t,1),m*B)
eq('local inverse determinant',s.Matrix([A,B,P,k]).jacobian([m,n,k,l]).det(),-k)

payload=dict(problem_id='examining-impact-forcing-function-inputs-jmbs2026109814', tool='SymPy', verified=True,
             source_sha256='91a83c47f9509eb474267b43c91a41f38c84bdaaeedde54b7e8cd1b9bd8b5657',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
