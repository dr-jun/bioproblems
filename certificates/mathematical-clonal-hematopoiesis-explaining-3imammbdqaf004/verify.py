"""Exact checks. arXiv 2401.05316, section 2 system (2), (*), (**), stability theorem and Global Stability remark. https://arxiv.org/abs/2401.05316"""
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

x,y,z,w,r,R,k,a,b,A,B,c,C,h,H,p = s.symbols("x y z w r R k a b A B c C h H p", positive=True)
f=c*((1+h*r)/(1+h*(x+k*y))-1)
g=C*((1+H*R)/(1+H*(x+y))-1)
F=s.Matrix([x*f-a*x+b*z,a*x-b*z,y*g-A*y+B*w,A*y-B*w])
check("healthy total",F[0]+F[1]-x*c*h*(r-x-k*y)/(1+h*(x+k*y)))
check("malignant total",F[2]+F[3]-y*C*H*(R-x-y)/(1+H*(x+y)))
for tag,u,v in [('empty',0,0),('normal',r,0),('coexist',(r-k*R)/(1-k),(R-r)/(1-k)),('malignant',0,R)]:
    for i,e in enumerate(F.subs({x:u,z:a*u/b,y:v,w:A*v/B})):
        check(f"{tag} core {i}",e)
check("lower collision",((r-k*R)/(1-k)).subs(R,r)-r)
check("upper collision",((R-r)/(1-k)).subs(r,k*R)-R)
check("normal invasion",g.subs({x:r,y:0})-C*H*(R-r)/(1+H*r))
check("malignant invasion",f.subs({x:0,y:R})-c*h*(r-k*R)/(1+h*k*R))
for v in [f,g]:
    check("exchange block polynomial "+str(v),s.det(p*s.eye(2)-s.Matrix([[v-a,b],[a,-b]]))-(p**2+(a+b-v)*p-b*v))
for off in [0,16]:
    q=s.symbols("q0:33")
    U,V=(q[j+off]+q[j+1+off]+2*q[j+2+off] for j in [4,8])
    W=q[11+off]+2*q[12+off]
    i,j,l=q[9+off]+q[10+off]+q[14+off]-q[7+off],q[11+off]+q[12+off]+q[15+off],q[16+off]
    for m,e in enumerate(s.Matrix([[ -i,0,0],[V,-j,0],[0,W,-l]])*s.Matrix([U*x/i,U*V*x/i/j,U*V*W*x/i/j/l])+s.Matrix([U*x,0,0])):
        check(f"feedforward {off} stage {m}",e)

payload = dict(problem_id="mathematical-clonal-hematopoiesis-explaining-3imammbdqaf004", tool="SymPy", checks=checks,
               source_sha256="fc3c49b1a9df64b41855101060a930d6c318636e0dbd233e83c817b6110d66c3", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
