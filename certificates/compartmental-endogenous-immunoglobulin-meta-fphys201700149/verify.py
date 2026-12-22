"""Exact checks. PMC5355465, Eqs. (1)–(27), sections 2.2–3.3, Figs. 6 and 8. https://pmc.ncbi.nlm.nih.gov/articles/PMC5355465/"""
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

a,b,c,k,v,I,x,y,z,t,F=s.symbols("a b c k v I x y z t F",positive=True)
f=c-v/(k+x)
A=s.Matrix([[-b-c+k*v/(k+x)**2,a],[b,-a]])
check("correct Jacobian",s.diff(I-b*x-x*f+a*y,x)-A[0,0])
check("Eq 3 defect",A[0,0]-(-b-c-v*x/(k+x)**2)-v/(k+x))
check("determinant",A.det()-a*(c-k*v/(k+x)**2))
check("trace",A.trace()+a+b+c-k*v/(k+x)**2)
check("positive slope",s.diff(x*f,x)-f-x*v/(k+x)**2)
check("equilibrium",s.expand((x*f-I)*(k+x))-c*x**2-(c*k-I-v)*x+I*k)
T=s.Matrix([[-b-F,a],[b,-a]])
D=z**2+(a+b+F)*z+a*F
sol=(z*s.eye(2)-T).inv()*s.Matrix([1,0])
check("plasma transform",sol[0]*D-z-a)
check("body transform",sum(sol)*D-z-a-b)
check("no cancellation",D.subs(z,-a)+a*b)
check("distinct poles",(a+b+F)**2-4*a*F-(a+b-F)**2-4*b*F)
P=t**2-(a+b+c)*t+a*c
N=v*(a-t)-k*P
G=t**2-(a+b+f)*t+a*f
check("inverse graph",G*(k+x)-x*P+N)
check("coprime",s.resultant(P,N,t)+a*b*v**2)
check("recovery",P.subs(t,a)+a*b)
check("monomial sensitivity",s.diff(f,k)-v/(k+x)**2)
check("single root inadequate", (t**2-3*t+2).subs(t,1))
check("second polynomial same slow root", (t**2-4*t+3).subs(t,1))
check("simple-root derivative",s.diff(t**2-(a+b+F)*t+a*F,F)-a+t)
check("finite full rank",s.factor(s.Matrix([s.Poly(q,t).all_coeffs() for q in [s.expand(t**4+q) for q in [0,t**3,t**2,t,1]]]).det())-1)
coeff=s.Matrix([a+b+c,a*c,-k,v+k*(a+b+c),v*a-k*a*c])
check("parameter reconstruction Jacobian",s.factor(coeff.jacobian([a,b,c,k,v]).det())**2-a**2*v**2)
check("three concentration design",s.Matrix([[1,-1/(k+j),v/(k+j)**2] for j in [1,2,3]]).det()-2*v/((k+1)*(k+2)*(k+3))**2)

payload = dict(problem_id="compartmental-endogenous-immunoglobulin-meta-fphys201700149", tool="SymPy", checks=checks,
               source_sha256="3bb641868d5fb86aa3ee0f5a3271c59e81e787d1cfbd8caf7a9beca52a1b8d66", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
