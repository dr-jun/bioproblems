import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

x,y,u,v,z=symbols("x y u v z",positive=True)
m=u*x+v*y
d=u*x**2+v*y**2
check('shape times scale',simplify(m**2/d*(d/m)-m)==0)
check('second factorial cumulant',simplify(m**2/d*(d/m)**2-d)==0)
check('third gap',expand(m*(u*x**3+v*y**3)-d**2-u*v*x*y*(x-y)**2)==0)
f=1/((2-z)*(3-2*z))
check('PG unequal zero mass',f.subs(z,0)==S.One/6)
check('PG approximation differs at zero',6**5>Rational(8,3)**9)
# n p_n = sum_{k=1}^n (q1^k + q2^k) p_{n-k}
a=[f.subs(z,0)]
for i in range(1,11):
    a.append(sum((S.Half**j+Rational(2,3)**j)*a[i-j] for j in range(1,i+1))/i)
check('forecast recurrence',a==[f.series(z,0,11).removeO().expand().coeff(z,i) for i in range(11)])
check('one sided cumulative remainder',0<1-sum(a)<S.One/20)
check('pure Poisson contrast variance',simplify((x*u+y*v)*x*y/(x+y)**2+x*u*(y/(x+y))**2+y*v*(x/(x+y))**2-x*y*(u+v)/(x+y))==0)

result = dict(problem_id='patient-recruitment-forecasting-clinical-trial-241117393', tool="SymPy", source_sha256='c0568d55b24d4b316235b774bbae0e920f5bac77b8ab1be7e9eff08b8c085fc1',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
