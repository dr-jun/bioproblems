import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

p,a,b,t=symbols("p a b t",positive=True)
H=p**4/(16+p**4)
check("Hill slope",simplify(diff(H,p)-64*p**3/(16+p**4)**2)==0)
check("Hill curvature",simplify(diff(H,p,2)-64*p**2*(48-5*p**4)/(16+p**4)**3)==0)
check("opposite regimes",diff(H,p,2).subs(p,1)>0>diff(H,p,2).subs(p,2))
K=(exp(-a*t)-exp(-b*t))/(b-a)
check("causal kernel",K.subs(t,0)==0 and simplify(diff(K,t)+b*K-exp(-a*t))==0)
check("coincident rates",K.limit(b,a)==t*exp(-a*t))
check("dc gain",simplify(((1/a-1/b)/(b-a))-1/(a*b))==0)
check("strict enhancement at half",H.subs(p,1)>2*H.subs(p,S.Half))

result = dict(problem_id='oscillations-p53-akt-network-nalpone0004407', tool="SymPy", source_sha256='3d506c2d20d30b05abf859f5740199678f21d4e9608acc0e7aa8f998353cec00',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
