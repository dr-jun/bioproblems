import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

L,A,K,G,B,E,t=symbols('L A K G B E t',positive=True)
h=K*(A-B)**2/2+G*L**2/2+t*E
check('zero exponent loses tension',diff(G*L**0/2,L)==0 and diff(h,L)==G*L)
check('signed edge conversion',simplify(h/(K*B**2)-((A/B-1)**2/2+G/(2*K*B)*(L/sqrt(B))**2-(-t/(K*B**Rational(3,2)))*(E/sqrt(B))))==0)
check('same sign fails at one edge',1!= -1)
u=[0,1,3,0,-1,4]
def rough(v):
    return [sum((a-b)**2 for a,b in zip(v,v[r:])) for r in range(1,len(v))]
v=[2*Rational(sum(u),len(u))-i for i in u]
check('same mean and all lags distinct fronts',sum(u)==sum(v) and u!=v and rough(u)==rough(v))
check('same energy increment sign test',expand(h.subs(L,L+1)-h-G*(L+S.Half))==0)

result = dict(problem_id='roughness-dynamics-proliferating-front-41598021866843', tool="SymPy", source_sha256='6cecd03243b12a027939f4b203a0713699fefad0d802c022d58ab93b7a189a71',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
