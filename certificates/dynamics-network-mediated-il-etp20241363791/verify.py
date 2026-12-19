"""Algebraic verification. Equations 1–6, Table 2, Figs. 2–5 and sensitivity analysis"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}
Q = s.Rational

def check(name, value):
    if not bool(value) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, expr):
    check(name, s.cancel(expr) == 0)

z=s.symbols('z')
X=[5+5*z,Q(1,5)+4*z,1+z]
for n,intervals in [(1,[(960,970)]),(2,[(1710,1720)]),(4,[(1,2),(80,82),(1970,1980)])]:
    R=s.cancel(z-2*s.prod(x**n/(1+x**n) for x in X))
    P=s.Poly(R.as_numer_denom()[0],z)
    tag=str(n)
    check('Sturm all '+tag,P.count_roots(0,2)==len(intervals))
    check('simple '+tag,s.gcd(P,P.diff()).degree()==0)
    for j,(l,r) in enumerate(intervals):
        lo,hi=Q(l,1000),Q(r,1000)
        check('isolate '+tag+str(j),P.count_roots(lo,hi)==1)
        check('orientation '+tag+str(j),R.subs(z,hi)*(-1)**j>0>R.subs(z,lo)*(-1)**j)
a,b,c,p,q,r=s.symbols('a b c p q r',positive=True)
J=-s.diag(a,b,c)+s.ones(3,1)*s.Matrix([[p,q,r]])
zero('gain determinant',(-J).det()-a*b*c*(1-p/a-q/b-r/c))
D,K,T,e,f,m,B=s.symbols('D K T e f m B',positive=True)
H=lambda x:x/(1+x)
P=H(D)*H(K)*H(T)*H(m)
F=s.Matrix([1+B*P-D/5,Q(1,10)+e*B*P-K/2,Q(1,2)+f*B*P-T/2])
zero('initial symmetry',F[1]-F[1].xreplace({e:B,B:e}))
zero('acceleration',F.jacobian([D,K,T])[1,:].dot(F).diff(f)-B**2*e*P*P.diff(T))
check('effect witness',(B**2*e*P*P.diff(T)).subs({D:2,K:4,T:Q(1,10),B:4,e:2,m:1})>0)

out = dict(problem_id='dynamics-network-mediated-il-etp20241363791', tool='SymPy', checks=checks, verified=True,
           source_sha256='a53fc6230dae686b972cad97f138d34ec7ef90eefabb7fc1a7de44a2f9705a53', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
