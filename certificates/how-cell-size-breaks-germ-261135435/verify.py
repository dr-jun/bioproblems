"""Exact checks. arXiv:2611.35435, Eq. full_system, parameter table, Results S is necessary for cell-fate bistability and Fig. 2. https://arxiv.org/abs/2611.35435"""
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

x,y,u,t=s.symbols("x y u t")
b=s.Rational(1,100)
a=lambda x:(x-b)*(1+4*x*x)
B=lambda x:10+48*x*x
h=lambda x:1+8*x**3
A=lambda t:8*t**3/(1+8*t**3)
m=lambda x:a(x)/B(x)
g=m(x)/h(x)
p=s.together(g.diff(x)).as_numer_denom()[0]
F=a(x)*h(y)-u*B(x)
G=a(y)*h(x)-u*B(y)
E=F.subs(y,x)
Q=s.cancel(s.resultant(F,G,y)/E)
Q=s.Poly(Q,x,u).primitive()[1].as_expr()
check("stationary elimination degree",s.degree(Q,x)-12)
check("fixed leading coefficient",s.diff(s.LC(Q,x),u))
check("no boundary for positive input",int(not s.cancel(Q.subs(x,b)/u**2).is_nonzero))
check("monotone local map",m(x).diff(x)-(2400*x**4+900*x**2+2*x+125)/(50*(24*x**2+5)**2))
check("single positive turning point",s.Poly(p,x).count_roots(b,s.oo)-1)
check("turning bracket",s.Poly(p,x).count_roots(s.Rational('0.3848768'),s.Rational('0.3848769'))-1)
Z=s.Poly(s.resultant(E,p,x),u).monic()
D=s.Poly(s.discriminant(Q,x),u)
W=s.Poly(s.resultant(E,Q,x),u)
check("critical input degree",Z.degree()-7)
check("unique input in physical interval",Z.count_roots(0,1)-1)
check("simple discriminant factor",s.gcd(D,Z).monic().as_expr()-Z.as_expr())
check("simple at threshold",s.gcd(D.diff(),Z).degree())
check("only zero and threshold for discriminant",D.count_roots(0,1)-2)
check("only zero and threshold for intersection",W.count_roots(0,1)-2)
check("same critical polynomial",s.gcd(W,Z).monic().as_expr()-Z.as_expr())
check("threshold bracket",Z.count_roots(A(s.Rational('0.1884316')),A(s.Rational('0.1884317')))-1)
for S,vs in [('0.1',['0.08940292']),('0.3',['0.64500860','0.03294814','2.12229270']),('5',['1.07458116','0.01072368','11.99442780'])]:
    z=A(s.Rational(S))
    for eq,vals,label in [(E,vs[:1],'diagonal'),(Q,vs[1:],'off')]:
        q=s.Poly(eq.subs(u,z),x)
        check(label+" root count at "+S,q.count_roots(b,s.oo)-len(vals))
        for v in vals:
            check("isolated "+S+" "+v,q.count_roots(s.Rational(v)-s.Rational('0.00000001'),s.Rational(v)+s.Rational('0.00000001'))-1)
vx=h(x).diff(x)/h(x)**2*(m(x)-u/h(y))
vy=h(y).diff(y)/h(y)**2*(m(y)-u/h(x))
check("exact potential",vx.diff(y)-vy.diff(x))
dx=b-x+u*(10+2*x*x/(s.S.One/4+x*x))/h(y)
check("strict dissipation",vx*dx+h(x).diff(x)/h(x)**2*B(x)/(1+4*x*x)*(m(x)-u/h(y))**2)
check("antisymmetric rate",dx.diff(x).subs(y,x)-dx.diff(y).subs(y,x)+B(x)/(1+4*x*x)*h(x)*g.diff(x)+(m(x)-u/h(x))*s.diff(B(x)/(1+4*x*x),x)+(m(x)-u/h(x))*B(x)/(1+4*x*x)*h(x).diff(x)/h(x))

payload = dict(problem_id="how-cell-size-breaks-germ-261135435", tool="SymPy", checks=checks,
               source_sha256="916e18db3d7b0b80af0a23e3f28a5f6e769511eaa2bd6092331dfad007767868", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
