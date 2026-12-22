import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

x=symbols("x",positive=True)
L=log((1+x)/(1-x))/2
d=x*L
B=(1+x**2)*L-x
check("slope D",simplify(diff(d,x)-L-x/(1-x**2))==0)
check("contact stiffness",simplify(diff(B,x)-2*x*diff(d,x))==0)
check("zero indentation",d.subs(x,0)==B.subs(x,0)==0)
check("quadratic limit",d.series(x,0,5).removeO()==x**2+x**4/3)
check("cubic force",B.series(x,0,6).removeO()==4*x**3/3+8*x**5/15)
check("positive bracket",B.subs(x,S.Half)>0)
check("dimensionless sensitivity",simplify(d*diff(B,x)/diff(d,x)-2*x*d)==0)

result = dict(problem_id='biological-mechanical-interplay-macro-41598018218606', tool="SymPy", source_sha256='7c90a578d9415b06453f0685a271d7660fb7f064291cf1fa2914db5b6d6a6107',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
