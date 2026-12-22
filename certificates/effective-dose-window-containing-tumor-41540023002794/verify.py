"""Reproducible checks for PMC10205748 · Eqs. (1)–(4), Fig. 2, Supplementary Theorems 1.1–1.4, Eqs. (12)–(19)."""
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


x,y,c,d,T,b,l,m,u=s.symbols("x y c d T b l m u", positive=True)
a=1-d
q=d/(c-1)
F=s.Matrix([x*(a-x-y),y*(1-c*x-y)])
J=F.jacobian([x,y])
for name,xx,yy in [("zero",0,0),("sensitive",a,0),("resistant",0,1),("saddle",q,a-q)]:
    for i in range(2):
        zero(name+str(i),F[i].subs({x:xx,y:yy}))
zero("saddle determinant",J.det().subs({x:q,y:a-q})-(1-c)*q*(a-q))
zero("invasion",J[1,1].subs({x:a,y:0})-(1-c*a))
zero("window width",(1-1/c)-(1-T)-(T-1/c))
zero("boundary",sum(F).subs(y,T-x)-(T*(a-T)+(T-x)*(d-(c-1)*x)))
zero("ratio",F[1]/y-F[0]/x-(d-(c-1)*x))
zero("Dulac",s.diff(F[0]/(x*y),x)+s.diff(F[1]/(x*y),y)+1/y+1/x)
zero("nonhyperbolic boundary",(a-q).subs(d,1-1/c))
H=x+y+b*u**2/2+l*(x*(1-x-y)-u*d*x)+m*F[1]
zero("Hamiltonian derivative",s.diff(H,u)-b*u+l*d*x)
zero("curvature failure",s.diff(H,x,2)+2*l)
zero("adjoint S",s.diff(H,x)-1-l*(1-2*x-y-u*d)+m*c*y)
zero("adjoint R",s.diff(H,y)-1+l*x-m*(1-c*x-2*y))
check("off diagonal",J[1,0].subs({x:0,y:1,c:2})==-2)
check("counter to unconditional containment",sum(F).subs({x:Q(1,20),y:Q(3,4),d:Q(1,4),c:2})>0)


payload = dict(problem_id='effective-dose-window-containing-tumor-41540023002794', source_xml_sha256='ace66c3b24532bf70a019d4856bc102d4b6206743df6a76194a363404152a375',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
