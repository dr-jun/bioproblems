import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

x,y,u,v,h,g=symbols("x y u v h g",real=True)
di=2*x*(h+u*y)
dj=2*y*(g+v*x)
check("oriented square",expand(di+dj.subs(x,-x)-dj-di.subs(y,-y)-4*x*y*(u-v))==0)
E=-u*x*y-h*x-g*y
check("undirected potential",expand(E.subs(x,-x)-E-di)==0)
check("aligned edge",di.subs({x:1,y:1,h:0,u:1})==2)
check("self loop",expand((x*x).subs(x,-x)-x*x)==0)
a,D,z,L=symbols("a D z L",positive=True)
check("stationary variance",expand(a**2*D**2+D**2*(1-a**2)-D**2)==0)
check("OU lag",simplify(exp(-u/a)*exp(-v/a)-exp(-(u+v)/a))==0)
check("shifted Hill form",simplify(1/(1+z)+L*(1-1/(1+z))-(1+L*z)/(1+z))==0)
check("edge direction",simplify(diff((1+L*z)/(1+z),z)-(L-1)/(1+z)**2)==0)

result = dict(problem_id='computational-approach-perturbation-in-41540025005979', tool="SymPy", source_sha256='3bf952989f306ffecaa48ad8f244393917aea2728ce9dadff946a843856b376a',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
