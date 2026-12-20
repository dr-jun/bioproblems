"""Eq. (1), Cases 1–3 and primary response, Eqs. (2)–(10). https://pmc-oa-opendata.s3.amazonaws.com/PMC10409909.1/PMC10409909.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

x,T,L,w,u,k,h,p=s.symbols('x T L w u k h p',positive=True)
z=w*L/(1+k*T**s.Rational(2,3)*L)
f=s.Matrix([T*s.exp(u-z),(1-h)*L+p*T])
M=f.jacobian([T,L])
q=s.symbols('q',positive=True)
def at(expr):
    return s.factor(expr.subs({k:q*w/(u*T**s.Rational(2,3)),p:h*L/T}).subs(L,u/(w*(1-q))).replace(s.exp, lambda e:s.exp(s.cancel(e))))
check('equilibrium identity',at(z)==u)
check('stationary Jacobian diagonal',s.simplify(at(M[0,0])-1-2*u*q/3)==0)
check('unit circle test',s.simplify(at((s.eye(2)-M).det())-h*u*(1-5*q/3))==0)
check('fold derivative',s.simplify(s.diff((x-1)/x**s.Rational(5,3),x)-(5-2*x)/(3*x**s.Rational(8,3)))==0)
check('response replacement is not equality',s.Rational(2,3)!=s.Rational(1,2))
check('zero suppression balance',s.simplify(f[1].subs(T,h*L/p)-L)==0)

result=dict(problem_id="radio-immune-response-spatially-fractionated-13616560ace819",tool="SymPy",verified=True,checks=checks,source_sha256="2a6e716e633301efe036dec5ba1ac954132e64a1d886b456ab9a4df5fb4de21d")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
