import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

u,r,V,D,q,z,v,s=symbols('u r V D q z v s',positive=True)
cl=Rational(149,10)*u**3*r
check('normalized clearance',simplify(cl/(70*u**4)-Rational(149,700)*r/u)==0)
check('equal per mass input',simplify(D*70*u**4/cl-700*D*u/(149*r))==0)
F=Matrix([[-(cl+q)/V,q/v],[q/V,-q/v]])
check('mass balance',simplify(ones(1,2)*F)==Matrix([[-cl/V,0]]))
check('two compartment area',simplify((-F.inv()*Matrix([D,0]))[0]/V-D/cl)==0)
check('stability',simplify(F.det()-cl*q/(V*v))==0 and F.trace().is_negative)
check('lognormal CV inversion',simplify(exp(log(1+Rational(185,100)**2))-1-Rational(185,100)**2)==0)
check('scaling ambiguity',simplify(cl.subs({u:2*u,r:r/8},simultaneous=True)-cl)==0)

result = dict(problem_id='physiologically-based-population-pharm-101111cts70247', tool="SymPy", source_sha256='f79ce5d8ae7d689ec01f986fc111e95c014ae5c4cde9b4de7b9ca6dd6bb7887f',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
