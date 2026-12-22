# PMC11066433 · Fig. 4A–C, Fig. S8B, STAR Methods Eqs. 1–6 and 12, Haga2023 bifurcation_analysis
import json, hashlib
from pathlib import Path
import sympy as s

Q = s.Rational
checks = {}


def test(name, claim, value=True):
    if not claim or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expr):
    test(name, s.simplify(expr) == 0, 0)


t,B,p,q=s.symbols('t B p q',positive=True)
a=Q(2,125)
d=Q(1,500)
b=Q(33,50000)
A=Q(59,25)
u=t**17+d
H=A*t**16/(t**16+a)
F=b/u
P=A*t**6/(t**16+a)*(u/(u+B)-t**10)
D=(6*a-10*t**16)*u*(u+B)+17*B*t**17*(t**16+a)-16*a*t**10*(u+B)**2
zero('equilibrium',(H+p)*(H*q/(H+p)/(F+q)-t**10)-t**10*(P.subs(B,b/q)-p))
zero('turns',s.cancel(s.diff(P,t)-A*t**5*D/(t**16+a)**2/(u+B)**2))
zero('strict ordering',s.diff(P,B)+A*t**6*u/(t**16+a)/(u+B)**2)
elim=s.resultant(D,s.diff(D,t),B)
roots=s.intervals(s.Poly(elim,t),inf=0,eps=Q(1,100000))
pos=[(lo,hi,m) for (lo,hi),m in roots if hi>0]
test('multiple root candidates',len(pos)==1 and 0<pos[0][0]<pos[0][1]<Q(66,100),pos)
j=Q(66,100)
low=(6*a-10*j**16)*d-16*a*j**10*(j**17+d+10*b)
test('D divided by u+B lower bound',low>0,low)
for C,l,h in [(0,15298,15299),(b,14186,14187),(b/2,14700,14701),(10*b,9701,9702)]:
    boxes=s.intervals(s.Poly(D.subs(B,C),t),inf=0,eps=Q(1,10**10))
    (x,y),m=boxes[0]
    test('simple unique '+str(C),len(boxes)==1 and x>0 and m==1,(x,y))
    ux=x**17+d
    uy=y**17+d
    L=A*x**6/(y**16+a)*(ux/(ux+C)-y**10)
    U=A*y**6/(x**16+a)*(uy/(uy+C)-x**10)
    test('peak '+str(C),Q(l,1000)<L<U<Q(h,1000),(l,h))
for i,x in enumerate([0,Q(3,5),Q(3,4),Q(9,10),1]):
    val=P.subs({B:Q(99,500),t:x})
    test('outside figure '+str(i),val>Q(1,50) if i%2 else val<Q(1,50),s.N(val,9))
w=s.together(P.subs(B,Q(99,500))-Q(1,50)).as_numer_denom()[0]
test('four simple equilibria',sum(m for box,m in s.intervals(w,inf=0))==4)


payload = dict(problem_id='positive-negative-feedback-regulation-tgf-isci2024109708', source_xml_sha256='610b0ec3cb1058eeeaa2ff334b15bd4346ee8d65e768517d6635e5775eea2627',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
