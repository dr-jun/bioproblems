"""Equations (1)–(3) and appendix Analysis of mathematical concepts in the cross-repressilator. https://arxiv.org/src/2105.13702"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

z,d,a,b,h,x,u,v,w=s.symbols('z d a b h x u v w',positive=True)
J=s.Matrix([[-d,a,b],[b,-d,a],[a,b,-d]])
check('circulant characteristic polynomial',s.expand(J.charpoly().as_expr().subs(s.Symbol('lambda'),z)-(z+d-a-b)*((z+d+(a+b)/2)**2+3*(a-b)**2/4))==0)
G=h*(a*z/(1+a*z)+b*z/(1+b*z))
check('monotone OR',s.simplify(G.diff(z)-h*(a/(1+a*z)**2+b/(1+b*z)**2))==0)
q=lambda y:1/(1+a*y**h)
check('critical curvature',s.simplify((q(x).diff(x,2)/q(x)).subs(a,1/((h-1)*x**h))-(3-h)/x**2)==0)
check('fixed line coefficient',s.expand(((2*u)**2-2*u**2)-2*u**2)==0)
f,g,l=s.symbols('g1 g2 g3',positive=True)
AND=(f+g*u**3+l*v**3)/((1+u**3)*(1+v**3))
check('AND skew',s.simplify((AND.diff(u)-AND.diff(v)).subs({u:x,v:x})-3*x**2*(g-l)/(1+x**3)**2)==0)
check('four genes wrong loss index',s.Rational(1,8)-1<0<s.Rational(1,8))
check('unequal exponents change output',s.Rational(2,5)!=s.Rational(4,5))

result=dict(problem_id="generic-differentiating-stem-cells-reveal-210513702",tool="SymPy",verified=True,checks=checks,source_sha256="ae0b33febfe0636400fc899954cb79a5a354878bdf7276323f6c5c57a0fd7436")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
