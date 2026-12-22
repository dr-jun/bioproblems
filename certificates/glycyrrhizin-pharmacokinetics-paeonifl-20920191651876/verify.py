import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

x,y,D=symbols("x y D",positive=True)
check("pair discrepancy",simplify((x+y)*(D/x+D/y)-4*D-D*(x-y)**2/(x*y))==0)
for auc,cl in [(28202,3651),(20229,4975)]:
    a=Rational(auc,100)+Rational(1,200)
    b=Rational(cl,100)+Rational(1,200)
    check("rounded mean product "+str(auc),a*b<20000)
    check("clearance lower bound "+str(auc),20000/a>b)
for ba,ab,r in [(2170,802,271),(2520,715,352)]:
    check("efflux ratio "+str(r),abs(Rational(ba,ab)-Rational(r,100))<Rational(1,200))
for th,v in [(258,5372),(162,8556)]:
    check("intrinsic scale "+str(th),abs(2000*Rational(693,1000)/Rational(th,10)-Rational(v,100))<Rational(1,200))
f,k,z=symbols("f k z",positive=True)
check("shared scale invisible",simplify(D*f*z/(k*z)-D*f/k)==0)

result = dict(problem_id='glycyrrhizin-pharmacokinetics-paeonifl-20920191651876', tool="SymPy", source_sha256='4344e8300673302bda4c213608ccaad4f67cf894e77a814654774972a1ce8f24',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
