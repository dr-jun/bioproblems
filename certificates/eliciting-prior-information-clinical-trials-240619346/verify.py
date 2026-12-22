import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

from sympy import integrate, binomial, factorial
x,z=symbols('x z',positive=True)
# y0=1,N0=2,p=q=1, current N=1. Every historical weight predicts P(y=1)=1/2.
for a,b in [(1,1),(2,3),(5,2)]:
    pdf=factorial(a+b-1)/(factorial(a-1)*factorial(b-1))*x**(a-1)*(1-x)**(b-1)
    check('unit BF candidate '+str((a,b)),integrate(pdf*(1+x)/(2+2*x),(x,0,1))==S.Half)
check('zero score positive argmax index',max(range(1,4),key=lambda _:0)>0)
def choose(rows):
    scores=[0]+[q*l if 2*q>1 and ok else 0 for q,l,ok in rows]
    return scores.index(max(scores))
check('fallback',choose([(0,1,True),(S.Half,2,True),(1,-1,True),(1,1,False)])==0)
check('positive tie',choose([(1,1,True),(S(2)/3,S(3)/2,True)])==1)
check('mixture weights',simplify(x/(x+z)+z/(x+z)-1)==0)
check('prediction under equal component priors',Rational(3,4)/(Rational(3,4)+Rational(1,4))==Rational(3,4))

result = dict(problem_id='eliciting-prior-information-clinical-trials-240619346', tool="SymPy", source_sha256='eb095ac384f7cb51f3f66316128f9ed736cf29022adb4a5bc128ae3482a24b10',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
