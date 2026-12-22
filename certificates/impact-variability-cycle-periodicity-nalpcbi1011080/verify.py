import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

t,p,e,u,v=symbols("t p e u v",real=True)
g=1+1/(1+exp(-24*(t-2*p/3)))
check("slope positive",diff(g,t).is_positive)
check("midpoint",g.subs(t,2*p/3)==Rational(3,2))
check("lag difference",simplify(2*(p+e)/3-(2*p+e)/3-e/3)==0)
check("period substitution",simplify(g.subs(p,p+e).subs(t,2*(p+e)/3)-Rational(3,2))==0)
check("range translation",expand((u+t)-(v+t)-u+v)==0)
# period law A has masses 1/2 at 1 and 3, B has masses 1/3, 1/2, 1/6 at 1, 2, 4
A={1:S.Half,3:S.Half}
B={1:S.One/3,2:S.Half,4:S.One/6}
for j in range(3):
    check("matched moment "+str(j),sum(x**j*A[x] for x in A)==sum(x**j*B[x] for x in B))
check("return time 3",all(3%x==0 for x in A) and not all(3%x==0 for x in B))

result = dict(problem_id='impact-variability-cycle-periodicity-nalpcbi1011080', tool="SymPy", source_sha256='2f9e47c75f0aa07a990f595897cf0b37cc7470d8ab50881005fd647646c3b118',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
