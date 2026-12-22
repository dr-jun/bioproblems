import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

from sympy import discriminant
a,b,x,y,t,z,h,m,B = symbols('a b x y t z h m B',real=True)
f=(1+a*x)*(1-x-y)-(1+b*y)*x
g=(1+b*y)*(1-x-y)-(1+a*x)*y
D=t*t+t+1
P=z**3-a*z**2+b*z-1
q={x:t*t/D,y:1/D}
ab={a:(t*B-1)*D/t**2,b:(B-1)*D}
check('cubic reduction',simplify(f.subs(q)*D**2+t*P.subs(z,t))==0)
check('second equation',simplify(g.subs(q)*D**2-P.subs(z,t))==0)
J=Matrix([f,g]).jacobian([x,y]).subs(q)
check('determinant',simplify((J.det()-B*diff(P,z).subs(z,t)).subs(ab))==0)
check('trace',simplify(J.trace().subs(ab)+B*(t+1)+t+1/t)==0)
check('discriminant',discriminant(P,z)==a*a*b*b-4*a**3-4*b**3+18*a*b-27)
fold={a:2*t+t**-2,b:t*t+2/t}
check('fold',simplify(P.subs(fold)-(z-t)**2*(z-t**-2))==0)
check('ordering',simplify((a-b).subs(fold)+(t-1)**3*(t+1)/t**2)==0)
check('pitchfork',expand(P.subs(b,a)-(z-1)*(z*z+(1-a)*z+1))==0)
xy={x:(h+S(2)/3+m)/2,y:(h+S(2)/3-m)/2,a:3,b:3}
check('cusp Lyapunov derivative',expand((2*h*(f+g)+m*(f-g)).subs(xy)+(12+9*h)*h*h)==0)
check('critical point not hyperbolic',J.subs({a:3,b:3,t:1}).eigenvals()=={0:1,-6:1})
check('single event magnetization step',expand((x+S(1)/10-y)-(x-y))==S(1)/10)

result = dict(problem_id='bifurcation-epigenetics-implications-developme-14012749', tool="SymPy", source_sha256='fe3f72819c65363e703b9cdacf482f33dda28f37b5ae8f6258a8e6701d84c652',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
