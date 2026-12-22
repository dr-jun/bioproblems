import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

f,I,R,Q,k,t,c,h,z=symbols('f I R Q k t c h z',positive=True)
L=Q*f*I/(Q+f*I/R)
check('log slope',simplify(diff(log(c*exp(-k*t)),t)+k)==0)
check('reciprocal form',simplify(1/L-1/(f*I)-1/(Q*R))==0)
check('low extraction gap',simplify(f*I-L-(f*I)**2/(Q*R+f*I))==0)
check('flow gap',simplify(Q*R-L-(Q*R)**2/(Q*R+f*I))==0)
for v in (f,I,Q,R):
    check('monotonicity '+str(v),diff(L,v).factor().is_positive)
check('inverse intrinsic',simplify(L.subs(I,h*Q*R/(f*(Q*R-h)))-h)==0)
check('product invariance',simplify(L.subs({I:z*I,f:f/z},simultaneous=True)-L)==0)
check('reported ratios',simplify(L.subs(R,S(13)/10)/L.subs(R,1)-13*(Q+f*I)/(13*Q+10*f*I))==0)

result = dict(problem_id='metabolism-oxycodone-hepatocytes-diffe-fphar201100087', tool="SymPy", source_sha256='9e1d67cf01d92dfd0272755ba9bc73abe4323d7f6d23eb950f9809da406e9f3e',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
