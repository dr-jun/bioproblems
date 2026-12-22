"""Exact checks. PMC8237246, (1)–(20), parameter subset selection. https://pmc.ncbi.nlm.nih.gov/articles/PMC8237246/"""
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

a,m,t,i,o,p,q=s.symbols("a m t i o p q")
u,v,k,b,c,d,e,f,g,h,j=s.symbols("u v k b c d e f g h j")
V=s.Matrix([u*i*t-v*o,k*o,b*a*t-c*p,d*p-e*t*m,f*a*p-g*q,h*q-j*p*m])
S=s.Matrix([[0,1,-1,0,-1,0],[0,0,0,1,0,1],[-1,1,-1,1,0,0],[-1,0,0,0,0,0],[1,-1,0,0,0,0],[0,0,1,-1,-1,1],[0,0,0,0,1,-1]])
check("rank",S.rank()-5)
for w in [[-1,-1,2,-1,1,1,0],[1,1,-1,1,0,0,1]]:
    check("balance "+str(w),sum(x**2 for x in (s.Matrix([w])*S)))
Z=s.Matrix([a,m,t,i,o,p,q])
H=S*V
check("initial monomer derivative",H[1].subs({p:0,q:0})+e*t*m)
# Taylor recursion by convolution, with 0 initial monomer.
X=[s.Matrix([0,0,t,i,0,0,0])]
for l in range(4):
    Y=H.jacobian(Z).subs(dict.fromkeys(Z,0))*X[l]
    for n in range(l+1):
        Y+=(H.jacobian(Z).xreplace(dict(zip(Z,X[n])))-H.jacobian(Z).subs(dict.fromkeys(Z,0)))*X[l-n]/2
    X.append(Y/(l+1))
    check(f"monomer order {l+1}",X[-1][1]-(u*k*b*d*i*t**2/24 if l==3 else 0))
check("residual curvature",(1+a**2)**2-1-2*a**2-a**4)

payload = dict(problem_id="parameter-subset-selection-fibrin-polymeriza-11538021008766", tool="SymPy", checks=checks,
               source_sha256="e92723177d2f49f08dac3eacb798f206ea83a668ed6033e6a67746ddd67085c0", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
