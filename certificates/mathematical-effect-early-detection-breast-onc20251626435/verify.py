"""Exact algebra for Eqs. (4)–(7), Theorems 2.1–2.4."""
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
x,y,a,b,c,d,k,p,m,q,e=s.symbols("x y a b c d k p m q e",positive=True)
X=x*(1-x-b*y/(c+y)-k/(a+d*x))
Y=y*(p*(1-y)*x/(m+x)-q*x-e)
params={x:R(1,2),y:R(1,2),a:1,b:R(1,5),c:R(1,2),d:8,k:2,p:R(3,50),m:R(1,2),q:R(1,100),e:R(1,100)}
zero("interior x",X.subs(params))
zero("interior y",Y.subs(params))
check("strict assumptions",(k-a).subs(params)>0 and (p/m-b/c-q).subs(params)<0)
J=s.Matrix([X,Y]).jacobian([x,y])
zero("origin",J.subs({x:0,y:0}).det()+e*(1-k/a))
zero("interior trace",J.subs(params).trace()+R(39,200))
zero("axis",X.subs(y,0)*(a+d*x)-x*((1-x)*(a+d*x)-k))
zero("vertex",4*d*(1-x)*(a+d*x)-(a+d)**2+(2*d*x-d+a)**2)
zero("immune nullcline",Y.subs(y,1-(m+x)*(q*x+e)/(p*x)))

out = dict(problem_id="mathematical-effect-early-detection-breast-onc20251626435", tool="SymPy", verified=True, checks=checks,
           source_sha256="b5ab55a36537988686032852173b31e65abc958132d20528ca8ca4fd767bd67d", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
