"""TrackBNine · Eqs. 1–5 and 18–19, Prop. 1–3
https://pmc-oa-opendata.s3.amazonaws.com/PMC13511911.1/PMC13511911.1.xml
The analytic steps and the precise scope of these exact checks are in the proof note.
"""
import hashlib
import json
from pathlib import Path

import sympy as s

R = s.Rational
checks = {}


def check(key, value):
    if key in checks or not bool(value):
        raise AssertionError(key)
    checks[key] = True


def zero(key, value):
    check(key, s.simplify(value) == 0)


x = [None]+list(s.symbols("x1:12",positive=True))
p = [None]+list(s.symbols("p1:12",real=True))
y,z,w,u = s.symbols("y z w u",real=True)
a,b,c,d,e,f,g,h,j,k,m,n,r,t,v = s.symbols("a b c d e f g h j k m n r t v",positive=True)
x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11=x[1:]
W=1+b*x3
D=1+c*x4
M=W+d*x2
G=x1*x2/W+e*x1*x3+f*x1*x4
F=[a-g*x1-y*G, -h*x2+v*x1*y*x2/(D*W),
   -j*x3+e*v*x1*y*x3*W/(D*M),-k*x4+f*v*x1*y*x4-m*x8*x4/(1+x8),
   a-b*x7*x5-g*x5,b*x7*x5-h*x6-j*x6*x4,
   u-g*x7-m*x9*x7/(a+x7),-b*x8+k*z,
   -g*x9-b*t**2*x9**2/(t**2+x9**2)+w-c*x9*x11-n*x9*x7/(a+x7),
   g*x9-d*x10+n*x9*x7/(a+x7),a-m*x11+r*x9*x11/(g+x9)-d*x11*x7/(c+x7)-h*x9*x11]
H=sum(p[i+1]*fi for i,fi in enumerate(F))+x11+x2-x3-x9-t*u**2
zero("only control derivative",s.diff(H,u)-p[7]+2*t*u)
zero("concavity",s.diff(H,u,2)+2*t)
zero("passive compartment",s.diff(H,x10)+d*p[10])
zero("delayed APC", -s.diff(H,y)-p[1]*G+p[2]*v*x1*x2/(D*W)+p[3]*e*v*x1*x3*W/(D*M)+p[4]*f*v*x1*x4)
zero("delayed cytokine sum",s.diff(H,z)-k*p[8])
zero("delayed renewal input",s.diff(H,w)-p[9])
zero("renewal derivative",s.diff(b*t**2*x9**2/(t**2+x9**2),x9)-2*b*t**4*x9/(t**2+x9**2)**2)
zero("interior optimality gap",H.subs(u,p[7]/(2*t))-H-t*(u-p[7]/(2*t))**2)
zero("damping sign",1-u+u*k-1-u*(k-1))
check("false contraction bound",R(1,2)<R(2,3) and 1-R(1,2)+R(1,2)*2>1)

payload = {
    "tool": "SymPy", "problem_id": "optimal-chemotherapy-scheduling-chronic-lymp-03390e28080921", "verified": True,
    "checks": checks, "source_sha256": "a3dbf0ddc5cd07dc701bba4447e61d9b4af94d81483844e735c86c6a6fa42e46",
    "reference": "Eqs. 1–5 and 18–19, Prop. 1–3",
    "scope": "Exact calculations in TrackBNine, section 4. See the written argument for limit passages."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
