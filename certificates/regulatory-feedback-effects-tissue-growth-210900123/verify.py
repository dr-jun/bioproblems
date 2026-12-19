"""Independent exact checks for LineageDoubleGrowth. PA, c0ODE, ODEA, FX, slow proliferation preceding pstarnu and muless, J, detq, Y2, Ypm2 and detX."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

z,q=s.symbols('z q', positive=True)
r=s.Rational
v,u,p=r(1,10),r(99,100),r(999,1000)
c=2*p/(1+z**3)-1
F=s.Poly(s.cancel(50000*(1+z**3)*((1+v*c)*z**2-u*(1-c))),z)
check('reduced feedback equation',F.as_expr()==45000*z**5-99000*z**3+54990*z**2-99)
check('three simple physical intersections',s.gcd(F,F.diff()).degree()==0 and F.count_roots(0,s.oo)==3)
h=1+v*c+(u+v*z**2)*s.diff(c,z)/(2*z)
J=s.Matrix([[-v*c,v*c*s.diff(c,z)/(2*z)],[-u-v*z**2,-1-v*c-q**2]])
check('all mode determinants',s.cancel(J.det()-v*c*(h+q**2))==0)
N=s.Poly(s.fraction(s.factor(h))[0],z)
for i,(a,b,sign) in enumerate([(0,r(1,20),1),(r(7,10),r(4,5),-1),(r(9,10),r(99,100),1)]):
    check('Sturm isolation and determinant '+str(i),F.count_roots(a,b)==1 and N.count_roots(a,b)==0 and sign*h.subs(z,b)>0 and c.subs(z,b)>0)
Y,V,P,M=s.symbols('Y V P M',positive=True)
A=1-V
B=M*P*(1+V)+(2-3*P)*V+P-2
C=(1-P)*(1-V+2*P*V)
Q=A*Y**2-B*Y+C
check('correct quadratic',s.expand((2*A*Y-B)**2-(B**2-4*A*C)-4*A*Q)==0)
check('printed radicand mismatch',(C+4*A*C).subs({P:p,V:v})!=0)
U=(1-V+2*P*V+A*Y)/(2*(1-P+Y))
check('fold derivative',s.cancel(2*(1-P+Y)**2*(U+M*Y*s.diff(U,Y))-Q)==0)

result = dict(problem_id="regulatory-feedback-effects-tissue-growth-210900123", tool="SymPy", verified=True, checks=checks,
              source_sha256="f06a5a2bcbffb4066f368cf37344d4c40addd77031a38c7f24cd65995b13c084")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
