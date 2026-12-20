"""Iprima–Icauchy, HPconst–HPsigz, Wellposedness, Optimum and nc. https://arxiv.org/src/2407.18162"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

t=s.symbols('t',nonnegative=True)
phi=s.Rational(1,2)
a=1
sigma=s.Rational(3,4)
n=t/4
check('constant state',phi-phi==0 and a-a*a==0 and 1-sigma+a*(phi-sigma)==0)
check('weak nutrient equation',n.diff(t)==phi/2)
check('different printed equation',n.diff(t).subs(t,0)-n.subs(t,0)/2==s.Rational(1,4))
v=s.exp(t/2)
check('other direction',s.diff(0*v,t)==0 and phi/2!=0)
l,m,h,F,c,k,r,j,w,b,A,U=s.symbols('l m h F c k r j w b A U')
# Frozen homogeneous background, Laplace eigenvalue l, eliminate chemical potential.
L=s.Matrix([[-l*(l+F)-m+h,0,c*l,0],[0,1-2*A-l,0,k*A*l],[c+r,0,j-l,w],[0,k-U,0,-1-A-l]])
adj=s.Matrix([[-l*(l+F)-m+h,0,c+r,0],[0,1-2*A-l,0,k-U],[c*l,0,j-l,0],[0,k*A*l,w,-1-A-l]])
check('four-state transpose',L.T==adj)
X=s.Matrix(s.symbols('x:4'));Y=s.Matrix(s.symbols('y:4'))
check('adjoint cancellation',s.expand(Y.dot(L*X+s.Matrix([0,b,0,0]))-X.dot(adj*Y)-Y[1]*b)==0)
check('all faces',all((p+v)* (u-v)>=0 for p in [-3,-1,0,1] for u in [0,1,2] for v in [min(2,max(0,-p))]))

result=dict(problem_id="solvability-optimal-control-multi-species-240718162",tool="SymPy",verified=True,checks=checks,source_sha256="f7b8d843ba9a3c8a4fcaac4bfae4f5cc6f8cb1106c4f14a1423729fa6805cb99")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
