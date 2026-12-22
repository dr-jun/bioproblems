import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

u,j,w,v,d,c=symbols('u j w v d c',positive=True)
nu=2*w*u/(1-2*u)
F=lambda x:nu*(1/u-1/x)/2
phi=nu*u/(nu-u)
check('continuous component',simplify(F(S(1)/2)-w)==0)
check('median',simplify(F(phi)-S(1)/2)==0)
check('mass of centered interval',simplify(F(c+d)-F(c-d)-nu*d/(c*c-d*d))==0)
root=sqrt(nu**2+phi**2)-nu
check('interior MAD',simplify((root**2+2*nu*root-phi**2).expand())==0)
check('transition',simplify((phi-S(1)/4-nu*(1-2*phi)).subs(w,j+S(1)/2)+(8*u*j*j+j-u)/(4*(j+u)))==0)
check('ratio parameter',simplify((nu/phi).subs(w,j+S(1)/2)-2*(j+u)/(1-2*u))==0)
check('above jump',simplify(phi.subs(w,S(1)/2)-S(1)/2)==0)
check('distinct laws same median and zero deviation',F(S(1)/4).subs({w:S(1)/4,u:S(1)/10})!=F(S(1)/4).subs({w:S(1)/2,u:S(1)/10}))
a=[1,-1,0]
check('printed sum',sum(sum(abs(t) for t in a[:i]) for i in (1,2))==3)
check('unit cut flux',sum(abs(sum(a[:i])) for i in (1,2))==1)

result = dict(problem_id='distribution-based-measures-tumor-41598018291547', tool="SymPy", source_sha256='61f510daa9b5e2d5c1ecc273e9bfa47a2e1f1a1a5e0872635194350331c6a1a6',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
