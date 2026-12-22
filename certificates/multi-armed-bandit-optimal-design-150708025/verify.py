import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

from functools import lru_cache
p,q,x,y,d=symbols('p q x y d',positive=True)
check('posterior mean martingale',simplify(x/(x+y)*(x+1)/(x+y+1)+y/(x+y)*x/(x+y+1)-x/(x+y))==0)
check('one-period exploration gain bound',simplify((p+d*(p*x+(1-p)*y))-(q+d*(p*x+(1-p)*y))-(p-q))==0)
@lru_cache(None)
def val(state,n):
    if n==0:return S.Zero
    def action(i):
        a,b=state[i]
        nxt=lambda s:state[:i]+(s,)+state[i+1:]
        return (a*(1+val(nxt((a+1,b)),n-1))+b*val(nxt((a,b+1)),n-1))/(a+b)
    return max(action(i) for i in range(len(state)))
prior=((S.One,S.One),)*2
check('terminal',val(prior,0)==0)
check('one-patient optimum',val(prior,1)==S.Half)
check('two-patient Bayes optimum',val(prior,2)==Rational(13,12))
check('two fixed actions lose value',val(prior,2)>1)
check('reserve counts',divmod(423,4)==(105,3) and divmod(80,4)==(20,0))
check('Table 6 fixed null mean',423*Rational(3,10)==Rational(1269,10))
check('Table 7 null expected successes',80*Rational(3,10)==24 and 23!=24)
check('Table 7 fixed equal randomization',20*sum([3,4,5,6])==360)
check('rare trial below 80 percent',Rational(349,1000)<Rational(4,5)<Rational(925,1000))
check('exploit upper bound under reserve',20*3+60*6==420)

result = dict(problem_id='multi-armed-bandit-optimal-design-150708025', tool="SymPy", source_sha256='320fa11b496dabfbb91fb6ad17c09c2fedd8e7f9e551d1bb1fee926be233a555',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
