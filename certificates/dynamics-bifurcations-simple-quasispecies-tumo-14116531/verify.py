"""Exact algebra for Reduced eqS, §§Equilibrium points, Stability analysis and bifurcations, Figs. 3–6 and Conclusions."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}

def check(name, condition):
    if not bool(condition) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, value):
    check(name, s.cancel(value) == 0)

R = s.Rational
a,b,c,u,v,x,y,z,t=s.symbols("a b c u v x y z t")
A=s.Matrix([[a,0,0],[u,b,0],[0,v,c]])
X=s.Matrix([x,y,z])
M=sum(A*X)
F=A*X-M*X
zero("simplex",sum(F)-M*(1-sum(X)))
zero("chart",(y*F[0]-x*F[1])/y**2-x/y*(a-b-u*x/y))
zero("second chart",(y*F[2]-z*F[1])/y**2-(v+(c-b-u*x/y)*z/y))
for i,(p,k) in enumerate([(s.Matrix([0,0,1]),c),(s.Matrix([0,b-c,v]),b),(s.Matrix([(a-b)*(a-c),u*(a-c),u*v]),a)]):
    for j,r in enumerate(A*p-k*p):zero("vector "+str(i)+" "+str(j),r)
    J=F.jacobian(X).subs(dict(zip(X,p/sum(p))))
    target=(t+k)*[(t-a+k)*(t-b+k),(t-a+k)*(t-c+k),(t-b+k)*(t-c+k)][i]
    zero("spectrum "+str(i),J.charpoly(t).as_expr()-target)
q=3*(R(42,100)-R(9,10))/(3-R(42,100))
check("published eigenvalue",q not in [R(-27,100),R(-48,100),-R(9,10)])
zero("double contact",s.diff(x*(a-b-u*x),x,2)+2*u)
zero("mixed",s.diff(x*(a-b-u*x),x,b)+1)

out = dict(problem_id="dynamics-bifurcations-simple-quasispecies-tumo-14116531", tool="SymPy", verified=True, checks=checks,
           source_sha256="bcba2e2fb4b6a0346e92572238cdcee6a63ed586aae0b4561939dd7a1833696d", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
