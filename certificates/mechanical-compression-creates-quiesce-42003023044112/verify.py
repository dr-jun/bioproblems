import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

from sympy import sin, cos, pi, integrate, Function
th,r,h,T,p,A=symbols('th r h T p A',positive=True)
R=Function('R')(th)
rho=R*sin(th)
z=R*cos(th)
v=-rho**2*diff(z,th)
check('disk formula',simplify(v-R**2*sin(th)**2*(R*sin(th)-diff(R,th)*cos(th)))==0)
check('boundary primitive',simplify((3*v-2*R**3*sin(th)+diff(R**3*sin(th)**2*cos(th),th)).expand().trigsimp())==0)
check('hemisphere',integrate(sin(th)**3,(th,0,pi/2))==S(2)/3)
check('flat theta reading',integrate(th*sin(th),(th,0,pi/2))==1)
check('ellipsoid volume',integrate(pi*r*r*(1-th**2/h**2),(th,0,h))==2*pi*r*r*h/3)
check('shape derivative',simplify(diff(T*2*pi*r**2-p*2*pi*r**3/3,r)/(2*pi*r**2)-2*T/r+p)==0)
check('balanced traction',simplify((A*(p-2*T/r)).subs(p,2*T/r))==0)
check('fixed volume area scale',simplify((r**2*h).subs(r,sqrt(1/h))-1)==0)

result = dict(problem_id='mechanical-compression-creates-quiesce-42003023044112', tool="SymPy", source_sha256='df0df0b0c9038ec335f397a2ac725153c2121f86fb02846fe7f1b7ee3db01c0f',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
