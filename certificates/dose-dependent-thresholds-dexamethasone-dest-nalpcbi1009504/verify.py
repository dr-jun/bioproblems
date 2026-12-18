"""Eqs (1)–(10), Fig 5 and its discussion
Exact supporting checks. See the proof note for quantified arguments."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []
def check(name, condition):
    if not bool(condition):
        raise ArithmeticError(name)
    checks.append(name)

def zero(name, expression):
    check(name, s.cancel(expression) == 0)


x,y,r,d,b,k,l,w,t,D,e,c,sigma = s.symbols("x y r d b k l w t D e c sigma", real=True)
f=s.Matrix([x*(r-b*x-k*y),y*(l*x-d)])
J=f.jacobian([x,y])
H=J.subs({r:b*x+k*y,d:l*x})
p=(t*s.eye(2)-H).det()
zero("quadratic",p-(t**2+b*x*t+k*l*x*y))
zero("imaginary part",p.subs(t,s.I*w).expand().as_real_imag()[1]-b*x*w)
zero("zero trace real part",p.subs({x:0,t:s.I*w})+w**2)
zero("discriminant threshold",s.discriminant(p,t)-4*l**2*x**2*
     (b/l+(b/(2*l))**2-(b*x+k*y)/(l*x)))
zero("Dulac divergence",s.diff(f[0]/(x*y),x)+s.diff(f[1]/(x*y),y)+b/y)
full=s.Matrix([f[0]-c*D*x,f[1]-e*D*y,-sigma*D])
zero("autonomous block", (t*s.eye(3)-full.jacobian([x,y,D])).det().subs(
    {D:0,r:b*x+k*y,d:l*x})-(t+sigma)*p)
check("stable tumour-only equilibrium",J.subs({r:1,d:2,b:1,k:1,l:1,x:1,y:0}).eigenvals()=={-1:2})
check("stable origin at negative effective growth",J.subs({r:-1,d:1,b:1,k:1,l:1,x:0,y:0}).eigenvals()=={-1:2})
zero("drug sign x",full[0].diff(c)+D*x)
zero("drug sign y",full[1].diff(e)+D*y)
check("zero effective death degeneracy",p.subs(x,0)==t**2)

payload = dict(problem_id="dose-dependent-thresholds-dexamethasone-dest-nalpcbi1009504", tool="SymPy", verified=True, checks=checks,
               source_sha256="876510a29c10338f559d11ad292bd851c6e5f7363f02f6f047f1c43d7b4c04ea", proof_note="docs/TrackBSeven_v1.0.0.md")
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
print(payload["problem_id"], len(checks), payload["sha256"])
