"""Independent mathematical checks. PMC12370192, Fig. 2, S1 Text §§1.5–1.9, (21)–(38) and (47)."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

g,h,m,x,y,d,k,b,c,e,u,v,w=s.symbols('g h m x y d k b c e u v w',positive=True)
X=s.Matrix([(g-h)*x,h*x-k*b,k*(b-c),k*(c-e)])
Y=s.Matrix([(g-m)*y,m*y-k*u,k*(u-v),k*(v-w)])
same('independent volume',sum(X)+sum(Y),g*(x+y)-k*(e+w))
X[0]=g*y/d-h*x
same('recruited volume',sum(X)+sum(Y),g*y*(1+1/d)-k*(e+w))
same('recruited positive ratio',d*(X[0]*y-x*Y[0])/y**2,g-(g+h-m)*d*x/y)
same('independent positive ratio',d*((g-h)*x*y-x*Y[0])/y**2,(m-h)*d*x/y)
s0=s.symbols('s',positive=True)
M=s.Matrix([[-k,0,0],[k,-k,0],[0,k,-k]])
H=((s0*s.eye(3)-M).inv()*s.Matrix([1,0,0]))[2]*k
same('three stage exit',H,(k/(s0+k))**3)
same('exit probability',H.subs(s0,0),1)
same('mean exit time',-s.diff(H,s0).subs(s0,0),3/k)
t=s.symbols('t',positive=True)
S=s.exp(-k*t)*(1+k*t+(k*t)**2/2)
same('survival density',-s.diff(S,t),k**3*t**2*s.exp(-k*t)/2)
same('initial load',S.subs(t,0),1)
same('fixed hazard ratio',g-(g+h)*g/(g+h),0)

report = dict(problem_id="mechanistic-modeling-suggests-stroma-nalpcbi1012839", tool="sympy-"+s.__version__, verified=True,
              source_sha256="79be28d9dd4e6bc80d9018db3eac6a9ee7c2584a0341b9cb8bc80be268ee0bd6", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
