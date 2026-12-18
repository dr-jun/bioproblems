"""Exact algebra for eq:model_1, thm2.a, thm2.b, thm2.2_p, thm2.2, thm2.aaa."""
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
x,a,b,c,d,e,g,k,m,h,u,v,z=s.symbols("x a b c d e g k m h u v z",positive=True)
H=x/(x+g)
D=d+e*x
M=m+k*H
N=v/M
E=a*(1-b*x)/c
F=h+u*k*N*H-D*E
P=c*(h*(m*g+(m+k)*x)+u*k*v*x)-a*(1-b*x)*D*(m*g+(m+k)*x)
zero("cleared cubic",P-c*F*(x+g)*M)
zero("endpoint",P.subs(x,0)-m*g*(c*h-a*d))
zero("leading",s.expand(P).coeff(x,3)-a*b*e*(m+k))
J=s.Matrix([[-a*b*x,-c*x,0],[u*k*N*H.diff(x)-e*E,-D,u*k*H],[-k*N*H.diff(x),0,-M]])
Z=a*b*x*D+c*x*(u*k*N*H.diff(x)-e*E)
Q=c*x*u*k**2*H*N*H.diff(x)
zero("characteristic",(s.eye(3)*z-J).det(method="domain-ge")-(z+M)*(z**2+(a*b*x+D)*z+Z)+Q)
zero("slope",M*Z-Q-M*c*x*F.diff(x))
zero("energy primitive",x*s.log(1+x/g).diff(x)-H)
zero("damping",x*s.diff(a*(1-b*x),x)-D+(a*b*x+D))
zero("tangent parameters",s.diff((11+16*x/(1+2*x))/(1+x)-16+4*x,x)-(2*x-1)**2*(4*x**2+16*x+9)/((1+x)**2*(1+2*x)**2))
zero("monotone naive",N.diff(x)+v*k*H.diff(x)/M**2)

out = dict(problem_id="tumor-immune-chronic-myeloid-leukemia-250313516", tool="SymPy", verified=True, checks=checks,
           source_sha256="9b6506506bca6095672db9ce9d16475ecfeb23a779dc9b05239e53407879ab93", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
