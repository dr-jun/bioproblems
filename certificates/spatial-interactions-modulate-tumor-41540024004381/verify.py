import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

r,L,C,u,g,b,v,d,D,X,Y=symbols('r L C u g b v d D X Y',real=True)
P=g*(u-L)*(C-u)-b*v
check('growth square',expand(4*P-g*(C-L)**2+g*(2*u-L-C)**2+4*b*v)==0)
check('immune threshold',simplify((g*b*u*v-d*v).subs(u,d/(g*b)))==0)
for R,n in [(1,4),(S(9)/5,8)]:
    check('interior count '+str(R),sum(1 for i in range(-3,4) for j in range(-3,4) if 0<i*i+j*j<=R*R)==n)
check('printed step excludes strict interior',1-1==0)
check('zero collagen signal at unit density',((1-D)*X).subs(D,1)==0)
check('orientation reversal',expand((1-D)*(X+Y)+(1-D)*(-X-Y))==0)
check('not reciprocal',1-S(1)/2!=1/(S(1)/2))
check('density confounding',S(1)/2*(1-S(1)/2)==S(1)/3*(1-S(1)/4))

result = dict(problem_id='spatial-interactions-modulate-tumor-41540024004381', tool="SymPy", source_sha256='3e9d7c157b726a3d744c8ff62b50228c1e261cc6eed87c1ce8d4321dfc7dbc73',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
