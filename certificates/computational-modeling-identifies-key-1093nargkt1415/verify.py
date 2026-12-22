"""Exact checks. PMC3985636, Methods, MARA linear model and differential motif activity, Fig. 1. https://pmc.ncbi.nlm.nih.gov/articles/PMC3985636/"""
from pathlib import Path
import hashlib
import json
import sympy as s

checks = []
def check(name, expr):
    v = s.simplify(expr)
    if v != 0:
        raise ArithmeticError((name, v))
    checks.append(dict(identity=name, residual=str(v)))

u,v,w,z,p,q,c,d,a,b=s.symbols('u v w z p q c d a b')
N=s.Matrix([[1,1,0],[0,1,1],[1,2,1]])
J=s.eye(3)-s.ones(3)/3
check("remove intercept",(J*s.ones(3,1)).norm()**2)
check("centering projection",(J**2-J).norm()**2)
check("rank", (J*N).rank()-2)
h=s.Matrix([1,-1,1])
check("motif ambiguity",(J*N*h).norm()**2)
g=s.Matrix([1,0,-1])
check("identifiable contrast",(g.T-s.Matrix([[1,-1,0]])*J*N).norm()**2)
x=s.Matrix([p,q,c])
check("invariant expression",sum((r**2 for r in J*N*(x+d*h)-J*N*x)))
check("invariant contrast",(g.T*(x+d*h)-g.T*x)[0])
check("counter: first coordinate",(x+d*h)[0]-x[0]-d)
V=s.Matrix([[a*a,z],[z,b*b]])
f=s.Matrix([1,-1])
check("covariance correction",(f.T*V*f)[0]-a*a-b*b+2*z)
check("common error cancels",(f.T*s.ones(2)*f)[0])

payload = dict(problem_id="computational-modeling-identifies-key-1093nargkt1415", tool="SymPy", checks=checks,
               source_sha256="059ceded1d44ec182a51cb3d6701131a25af7243accc44e8b1b5ca996550f429", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
