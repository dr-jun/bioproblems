import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

k,b=symbols("k b",positive=True)
a=k/(1+b)
U=1/k**2-1/a**2
V=2/k**2-2/(k*a)
check("first sign",simplify(U+b*(2+b)/k**2)==0)
check("second sign",simplify(V+2*b/k**2)==0)
check("invalid logs",U.subs({k:2,b:1})==-Rational(3,4) and V.subs({k:2,b:1})==-S.Half)
check("real ratio",simplify(U/V-1-b/2)==0)
T=10*log(1+b/2)/(k-a)
check("boundary extension",T.limit(b,0)==5/k)
check("strict timing slope",simplify(diff(T,b)*b**2*k/10-b*(1+b)/(2+b)+log(1+b/2))==0)
check("positive slope margin",simplify(b*(1+b)/(2+b)-b/2-b**2/(2*(2+b)))==0)
t,r,s=symbols("t r s",positive=True)
check("rate crossing",simplify(exp((r-s)*log(k)/(r-s))-k)==0)

result = dict(problem_id='prediction-optimal-contrast-times-1jbo2511116005', tool="SymPy", source_sha256='971cd3e9f752834496c97b3cd115a41f528cbdd11f45de9d1a8a95ed116a59c3',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
