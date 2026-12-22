"""Reproducible checks for PMC13549800 · Eqs. (1)–(6), Thms. 1–2, Tables 1–2, Appendix A1–A3 and confidence sets."""
import hashlib
import json
from pathlib import Path
import sympy as s
Q = s.Rational
checks = {}


def check(name, predicate, value=True):
    if not bool(predicate) or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expression):
    check(name, s.simplify(expression) == 0, 0)


x,y,z,a,b,c,k=s.symbols('x y z a b c k',positive=True)
l,d,u,v=y+z,x+z,b+c,a+c
t=s.Matrix([1-u/l,1-v/d])
J=t.jacobian([x,y,z,a,b,c])
A=s.Matrix([x,y,z])
B=s.Matrix([a,b,c])
V=s.diag(s.diag(*A)-A*A.T,k*(s.diag(*B)-B*B.T))
W=J*V*J.T
for i,(m,n) in enumerate([(l,u),(d,v)]):
    zero('variance '+str(i),W[i,i]-n**2*(1-m)/m**3-k*n*(1-n)/m**2)
    zero('gradient control '+str(i),J[i,2]-n/m**2)
    zero('gradient screen '+str(i),J[i,5]+1/m)
zero('covariance',W[0,1]-u*v*(z-l*d)/(l*d)**2-k*(c-u*v)/(l*d))
check('double sign cancellation',((-J)*V*(-J.T)-W).applyfunc(s.simplify).is_zero_matrix)
w,r,s0,t0=s.symbols('w r s0 t0',positive=True)
zero('stage gap',l*r-l*(w*s0+l*r)-l*(w*(r-s0)+(1-w-l)*r))
var=lambda p,q:q**2*(1-p)/p**3+k*q*(1-q)/p**2
check('printed first variance factor',var(Q(1,2),Q(1,8)).subs(k,1)==Q(1,2))
check('printed is different',Q(1,8)/Q(1,2)**2*Q(1,4)+Q(7,16)!=var(Q(1,2),Q(1,8)).subs(k,1))
for i,(E,L,e,h,S0,M0) in enumerate([('0.01','0.02','0.1','0.75',0,0),('0.012','0.017','0.28','0.714','0.15','0.031375'),('0.013','0.017','0.08','0.714','0.15','0.176375'),('0.01','0.02','0.1','0.625',0,'0.15625')]):
    E,L,e,h=map(Q,(E,L,e,h))
    p=1-L/Q('.02')
    q=1-(E*e+L*h)/Q('.016')
    check('printed table '+str(i+1),(p,q)==(Q(S0),Q(M0)),(p,q))
    check('strict covariance '+str(i+1),L*h>L*(L*h+E*e))
# Error-free trial distribution S=a/8,M=5b/32 and independent trial noise Z at both endpoints.
import itertools
rows=[(Q(i,8),Q(5*j,32),Q(h,32)) for i,j,h in itertools.product((0,1),(0,1),(-1,1))]
def cov(P,Q):
    return sum(x*y for x,y in zip(P,Q))/len(P)-sum(P)*sum(Q)/len(P)**2
X,Y,Z=zip(*rows)
check('zero latent association',cov(X,Y)==0)
O=[x+z for x,y,z in rows]
R=[y+z for x,y,z in rows]
check('spurious slope',cov(O,R)/cov(O,O)==Q(1,5))
# Exact conditional finite-binomial witness, identical true late/death indicators.
def wgt(i):return Q(s.binomial(2,i),4)
pts=[(1-Q(i,j),wgt(i)*wgt(j)*Q(4,3)) for i in range(3) for j in (1,2)]
mu=sum(x*w for x,w in pts)
zero('finite conditional bias',mu-Q(1,6))
check('positive sample spread',sum((x-mu)**2*w for x,w in pts)>0)


payload = dict(problem_id='bias-meta-analytic-modeling-101002sim70731', source_xml_sha256='b3e472b95d0ecfc1da4dd5f4cb071d77919ecb3ecad73cd8ac33bd3d82af48e7',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
