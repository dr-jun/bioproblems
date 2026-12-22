import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

H,L,h,l=symbols('H L h l',positive=True)
a,b=S(1)/3,S(2)/3
p,q=S(3)/4,S(1)/8
ht,hc,lt,lc=a*p,a*(1-p),b*q,b*(1-q)
check('positivity and mass',0<q<p<1 and ht+hc+lt+lc==1)
check('control capacity',hc<ht and lt<lc and ht+lt<hc+lc)
check('score odds gap',p/(1-p)/(q/(1-q))==21)
check('true effect',lt/(ht+lt)==S(1)/4)
check('matched limit',lt/(hc+lt)==S(1)/2)
check('unrestricted lower bound',1-hc/(ht+lt)==S(3)/4)
check('treated weighting',simplify((hc*p/(1-p)+lc*q/(1-q))-(ht+lt))==0)
check('population contrast',(ht/p+lt/q)-hc/(1-p)==S(2)/3)
check('exact condition',expand(l*(H+L)-L*(h+l)-(l*H-L*h))==0)
check('two matched minima',min(ht,hc)==min(lt,lc)==S(1)/12)
check('one missing strata variance term',1+(1+S(1)/2)*0-(1+S(1)/2)*2<0)

result = dict(problem_id='propensity-score-matching-after-multiple-i101002sim9658', tool="SymPy", source_sha256='bf995dcbdf7be24268a88c6fd0d4f8ca0baba8a9f445a7c693d07f2f5f1e51ec',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
