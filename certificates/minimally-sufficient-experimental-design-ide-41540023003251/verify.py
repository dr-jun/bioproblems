import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

from itertools import combinations, product
T=list(range(1,31))
two=set(combinations(T,2))
three=set(combinations(T,3))
P=set(product([4],range(5,11),range(16,31)))
base={(1,3),(3,4),(4,6),(4,7),(4,10),(4,13)}
check('one day',len(T)==30)
check('two days',len(two)==435)
check('three days',len(three)==4060)
check('recommendation',len(P)==90 and P<three)
check('projection',len([r for r in three if r[0]==4 and r[1]<=16])==234)
check('two-day reported points',len(base)==6 and base<two)
check('table nominal rounding',round(600/435,2)==1.38)
check('one of 435',22*S(1)/100<100*S(1)/435<24*S(1)/100)
check('seven of 435',round(700/435,2)==1.61)
check('sample success',S(80)/1126< S(8)/100 and 59*S(100)/80==S(295)/4)
check('P sampled',S(40)/100*80==32)
x,y,z,t=symbols('x y z t',real=True)
J=Matrix([[x,y],[z,t]])
check('information determinant',expand((J.T*J).det()-(x*t-y*z)**2)==0)
check('one row rank',Matrix([[x*x,x*y],[x*y,y*y]]).det()==0)
check('misleading minima',[(x*x-1).subs(x,i) for i in (-1,1)]==[0,0])
check('bounded uniqueness gap',simplify(1-(x/(1+x))**2-(1+2*x)/(1+x)**2)==0)

result = dict(problem_id='minimally-sufficient-experimental-design-ide-41540023003251', tool="SymPy", source_sha256='ed5f4b49fdaeae660c499cfdb5a3e30cd805d4bf3c016dc05a89fc39ec591844',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
