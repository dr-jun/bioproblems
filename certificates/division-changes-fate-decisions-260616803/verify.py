"""Exact checks. arXiv 2606.16803, Main Text, Table 1, Fig. 2, Appendices B–G especially E and F. https://arxiv.org/abs/2606.16803"""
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

a,b,L,t,x,y,u=s.symbols("a b L t x y u",positive=True)
S=x+(a-b)*(1-x)/(a-1)
X=L*s.exp(t)-a*t
Y=L*s.exp(t)-b*t
check("standard coincidence",(a-x)/(a-1)-(b-S)/(b-1))
check("division map",X+a*t-L*s.exp(t))
check("division gap",Y-X-(a-b)*t)
check("strict ordering",S.subs(x,X)-Y-(a-b)*(1+t-L*s.exp(t))/(a-1))
check("unfolded high boundary",s.exp(t)/2-s.exp(t-s.log(2)))
check("upper excess",s.integrate(S-x,(x,0,1))-(a-b)/(2*(a-1)))
I=s.integrate(t*(a-L*s.exp(t)),(t,0,u))
check("exact lower excess",I-(a*u**2/2-L*((u-1)*s.exp(u)+1)))
check("endpoint reduction",I.subs(s.exp(u),a*u/L)-a*u+a*u**2/2+L)
check("linearized lower excess",s.integrate((L-x)/(a-1),(x,0,L))-L**2/(2*(a-1)))
check("area derivative",s.diff(I,u)-u*(a-L*s.exp(u)))
check("no disagreement",S.subs(b,a)-x)
check("family example",S.subs({x:s.Rational(4,5),a:4,b:3})-s.Rational(13,15))
check("cycle map",s.solve(s.Eq(x,(x+a*L)/2),x)[0]-a*L)
check("maximum limit",s.limit((a-b)*(1-L**2)/(2*(a-1)),a,s.oo)-(1-L**2)/2)
check("average volume",s.integrate(s.log(2)*s.exp(t),(t,0,s.log(2)))/s.log(2)-1)

payload = dict(problem_id="division-changes-fate-decisions-260616803", tool="SymPy", checks=checks,
               source_sha256="1e95b2b413393f8606d341a28f979f38e87f44daba098dff8d5b4126cb0ab1e8", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
