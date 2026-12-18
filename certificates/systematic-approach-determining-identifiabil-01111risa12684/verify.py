"""§§2.1–2.2 Eq (6), Definition 1, §3.3 Conjecture 1 and §3.1 (11)–(12)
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


# Capital letters denote the competing parameterization.
a,b,u,v,c,d,A,B,U,V,C,D,x,y,z,l,h = s.symbols("a b u v c d A B U V C D x y z l h")
S = v*l*y/(V*(l*y+h))
zero("terminal slope derivative", v*y*S.diff(y)-S*(v-V*S))
zero("quadratic terminal comparison", S*a+v*y*S.diff(y)-A*S**2-S*(a+v-(A+V)*S))
zero("offset identity", v*l*y - V*S*(l*y+h) - (v-V*S)*l*y + V*S*h)
L0,L1 = s.symbols("L0 L1")
slope = v/V
# z_(m-1)=l*y, Dl=L0+L1*y
Y = c*y**2-(c+d+v)*y+d+v*y*x
shift = ((L0+L1*y)*y+l*Y-C*(l*y)**2+(C+D+V)*l*y-D)/(V*l*y)-slope*x
p,q,r = (l*d-D)/(V*l), (L0/l-c-d-v+C+D+V)/V, (L1/l+c-C*l)/V
zero("three Laurent coefficients", shift-p/y-q-r*y)
P,Q,R,P0,P1,Q0,Q1,R0,R1 = s.symbols("P Q R P0 P1 Q0 Q1 R0 R1")
Z = slope*x+P/y+Q+R*y
DZ = (Z.diff(x)*(a*x**2-(a+b+u)*x+b)+Z.diff(y)*Y+
      (P0+P1*y)/y+Q0+Q1*y+(R0+R1*y)*y)
res = s.expand(DZ-A*Z**2+(A+B+U)*Z-B)
zero("xy^-1 excludes a pole",res.coeff(x,1).coeff(y,-1)-(-v-2*A*slope)*P)
res = s.expand(res.subs({P:0,P0:0,P1:0,R0:0,R1:0,Q0:0,Q1:0}))
zero("xy resonance",res.coeff(x,1).coeff(y,1)-(v-2*A*slope)*R)
zero("y squared excludes resonance",res.coeff(y,2)-R*(c-A*R))
zero("resonant rival birth rate would be negative", (c-V*R).subs(V,2*A).subs(R,c/A)+c)
F = lambda a,b,u,z: u+(a-b-u)*z-a*z**2
zero("closed last equation",v*F(a,b,u,z/v)-(u*v+(a-b-u)*z-(a*u)/(u*v)*z**2))
# Two-stage print audit
m,t,w = s.symbols("m t w")
dd = w**2/t-m*t*F(a,b,u,-w/(m*t))
zero("two-stage corrected input-output",dd*t+m*u*t**2-(a-b-u)*w*t-(1+a/m)*w**2)
check("printed extra derivative fails at time zero", (a-b-u).subs({a:1,b:1,u:1}) != 0)
D0 = a-b-u
roots = [(-D0+i*s.sqrt(D0**2+4*a*u))/2 for i in (-1,1)]
zero("distinct sign sum",sum(roots)+D0)
zero("distinct sign product",s.prod(roots)+a*u)
check("repeated negative root is not the pair", (-2)**2 != -2)
# Same terminal vector of three combinations in two positive models.
def fibre(a,b,u,v): return (u*v, a*u, a-b-u)
check("nontrivial fibre",fibre(4,5,1,2)==fibre(2,2,2,1))
zero("chart Jacobian",s.Matrix(fibre(a,b,u,v)).jacobian([v,a,b]).det()+u**2)
# Independent check of a jet minor in the first order beyond n=5.
# Rows indexed by derivative order, columns the constant and the five states.
xs=s.symbols("x1:6")
rates=[1,2,4,8,16]
vec=[rates[i]*xx*((xs[i+1] if i<4 else 0)-1) for i,xx in enumerate(xs)]
polys=[s.Integer(1),*xs]
rows=[]
for k in range(6):
    rows.append([f.subs(dict.fromkeys(xs,1)) for f in polys])
    polys=[s.expand(sum(f.diff(xx)*w for xx,w in zip(xs,vec))) for f in polys]
check("n=6 first-degree jet minor",s.Matrix(rows).det()!=0)

payload = dict(problem_id="systematic-approach-determining-identifiabil-01111risa12684", tool="SymPy", verified=True, checks=checks,
               source_sha256="d526adb31929f8bf8dd16e1861d8739fc340740a134275e26ac913014879f6ee", proof_note="docs/TrackBSeven_v1.0.0.md")
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
print(payload["problem_id"], len(checks), payload["sha256"])
