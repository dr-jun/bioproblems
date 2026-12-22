"""Exact checks. PMC4897590, equations (1)–(24), Theorems 1–5, especially Theorem 5. https://pmc.ncbi.nlm.nih.gov/articles/PMC4897590/"""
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

T,H,R,z = s.symbols('T H R z',positive=True)
a,b,c,d,m,n,g,e,K=s.symbols("a b c d m n g e K", positive=True)
Q=s.Rational
F=s.Matrix([1+a*T*(1-T)-T*H,H*(b*R-c-d*T),R*(m*(1-R)-n*H-g+e*T/(T+K))])
J=F.jacobian([T,H,R])
params={a:1,b:1,c:Q(1,4),d:Q(1,2),m:8,n:1,g:Q(5,2),e:3,K:1}
A,D=J[0,0],J[2,2]
G=e*K/(T+K)**2
check('corrected (18)',((z*s.eye(3)-J).det()-(z**3-(A+D)*z**2+(A*D+b*n*R*H-d*H*T)*z+d*D*H*T+b*G*H*T*R-b*n*A*H*R)).subs(c,b*R-d*T))
for idx,(u,v,w) in enumerate([(Q(1,2),Q(5,2),Q(1,2)),(1,1,Q(3,4))]):
    point={T:u,H:v,R:w}
    for j,f in enumerate(F.subs(params).subs(point)):
        check(f"equilibrium {idx} component {j}",f)
    poly=(z*s.eye(3)-J.subs(params).subs(point)).det()
    check(f"Jacobian {idx}",poly-[z**3+13*z**2/2+85*z/8+Q(35,24),z**3+8*z**2+49*z/4-Q(15,16)][idx])
    if idx==0:
        _,l,h,r=s.Poly(poly,z).all_coeffs()
        check("positive Hurwitz margin",l*h-r-Q(3245,48))
        if min(l,h,r,l*h-r)<=0:raise ArithmeticError
check("two admissible roots", (F[2]/R).subs(params).subs({H:1/T+1-T,R:Q(1,4)+T/2})+(T-1)*(2*T-1)*(3*T+2)/(2*T*(T+1)))
u,v,w=s.symbols("u v w",positive=True)
diff=F[0]/T,F[1]/H,F[2]/R
V=sum((j-i)*(q-q.subs({T:u,H:v,R:w})) for i,j,q in zip([u,v,w],[T,H,R],diff))
check("corrected entropy derivative",V+(a+1/T/u)*(T-u)**2+m*(R-w)**2+(1+d)*(T-u)*(H-v)+(n-b)*(R-w)*(H-v)-e*K/(T+K)/(u+K)*(R-w)*(T-u))
check("positive derivative",V.subs(params).subs({u:Q(1,2),v:Q(5,2),w:Q(1,2),T:Q(3,5),H:Q(3,2),R:Q(1,2)})-Q(8,75))

payload = dict(problem_id="immune-response-tumor-cells-prey-11552014346597", tool="SymPy", checks=checks,
               source_sha256="f42ca412f28f5cd78d7a2f108ac8f70bf573616e6b329cdade34c1fc0c9606b7", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
