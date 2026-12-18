"""Exact algebra for Eqs. (6)–(9), (19)–(26), physical quadrant and Regimes I–IV."""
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
u,v,c,d,f,a,z=s.symbols("u v c d f a z")
X=u*(1-u-c*v)
Y=v*(d-v-f*u)+a
F=Y.subs(u,1-c*v)
J=s.Matrix([X,Y]).jacobian([u,v])
zero("P3",J.subs({u:1,v:0}).trace()-(d-f-1))
zero("coexistence determinant",J.det().subs(u,1-c*v)+(1-c*v)*F.diff(v))
zero("coexistence trace",(J.trace()+u+v+a/v).subs(u,1-c*v)-F/v)
zero("fold",s.discriminant(F,v)-(f-d)**2+4*(c*f-1)*a)
zero("contact",c**2*F.subs(v,1/c)-c*d+1-c**2*a)
zero("Dulac",s.diff(X/(u*v),u)+s.diff(Y/(u*v),v)+1/v+1/u+a/(u*v**2))
for i,h in enumerate([R(1,12),R(1,4)]):
    par={c:2,d:1,f:2,a:R(1,16),v:h,u:1-2*h}
    zero(f"steady {i}",X.subs(par)**2+Y.subs(par)**2)
    check(f"type {i}",J.trace().subs(par)<0 and (-1)**i*J.det().subs(par)>0)

out = dict(problem_id="dynamic-competitive-lotka-volterra-tumor-nalpone0329087", tool="SymPy", verified=True, checks=checks,
           source_sha256="20adc06bc24e863135ddf8b21b2ad96347cd4d42b858c6f0fcfe18a74e6fb75b", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
