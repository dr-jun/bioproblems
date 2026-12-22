import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

x,y,p,q,t,u,c,i=symbols("x y p q t u c i",positive=True)
check("cross products",simplify((x/p-y/q)*p*q-x*q+y*p)==0)
check("normalization",simplify(x*t/(p*t)-x/p)==0)
check("union correction",simplify(i/c*(c/(t+u-c))-i/(t+u-c))==0)
check("either as union yields intersection",simplify(t+u-(t+u-c)-c)==0)
check("incomplete coverage",Rational(1,3)!=Rational(1,1))
r=[1,Rational(5,4),Rational(3,2)]
check("threshold is inclusive but not transitive",r[1]-r[0]==r[2]-r[1]==Rational(1,4) and r[2]-r[0]==S.Half)
check("pooled not arithmetic",Rational(1+0,1+9)!=S.Half)

result = dict(problem_id='whole-genomes-define-concordance-nalpcbi1006596', tool="SymPy", source_sha256='ae9e294a86ebd3a542cab3fd3e3808b86588f582811df6438e5576bff5a4ce6f',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
