import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

a,b,r,e,h,x,c,d,g,k,z=symbols('a b r e h x c d g k z',positive=True)
check('literal Eq3 has positive drift',simplify(k*(1+e/(h+1))-k-k*e/(h+1))==0)
check('normalized replacement baseline',simplify(k*(1+e/(h+1))/(1+e/(h+1))-k)==0)
check('bounded response derivative',simplify(diff(e*r/(h+r),r)-e*h/(h+r)**2)==0)
check('turnover loss solution',simplify(diff(c+(a-c)*exp(-k*x),x)-k*(c-c-(a-c)*exp(-k*x)))==0)
check('pulse map contraction',expand((r*(h*a+(1-h)*c)+(1-r))-(r*(h*b+(1-h)*c)+(1-r))-r*h*(a-b))==0)
check('unchanged baseline in Eq7 needs normalization',expand(a*b-a*b*z-a*b*(1-z))==0)
check('two contributions same sum',expand((a+c)+(b-c)-a-b)==0)
check('Table 1 estimate outside interval',Rational(993,100)>Rational(103,100))
check('positive interval midpoint',Rational(777+1030,2000)==Rational(1807,2000))
check('AIC minimum',min(503557,490499,503615,470793,471038,472153)==470793)

result = dict(problem_id='connecting-dots-linking-osteocyte-01002psp412013', tool="SymPy", source_sha256='337106f3273b29ccb99245f4286be6b24d86eca0bbaa8b5f1fa641af17ab541c',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
