# PMC13025707 · §§2.1.2, 3.1–3.2, Eqs. (13)–(18), (20), (26)–(31), Figs. 2–3
import json, hashlib
from pathlib import Path
import sympy as s

Q = s.Rational
checks = {}


def test(name, claim, value=True):
    if not claim or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expr):
    test(name, s.simplify(expr) == 0, 0)


x,a,b,g,t,z,r,d=s.symbols('x a b g t z r d', real=True)
K=g*x**3/3+a*x**2/2+b*x
U=-g*x**4/12-a*x**3/6-b*x**2/2
zero('gradient',s.diff(U,x)+K)
zero('curvature',s.diff(K,x)-g*x**2-a*x-b)
zero('stationary value',U.subs(b,-g*x**2/3-a*x/2)-(g*x**4+a*x**3)/12)
R=s.exp(r*z*t/(1-r**2)-r**2*t**2/(2*(1-r**2)))
zero('Gaussian second coefficient',s.diff(R,t,2).subs(t,0)/2-r**2*(z**2-(1-r**2))/(2*(1-r**2)**2))
zero('mutual information parity',-s.log(1-r**2)/2+s.log(1-(-r)**2)/2)
for rho,den,expected in [(Q(3,5),Q(4,5),Q(5,24)),(Q(4,5),Q(3,5),Q(5,8)),(Q(24,25),Q(7,25),Q(675,224))]:
    key=str(rho)
    zero('Gaussian '+key,1-rho**2-den**2)
    beta=1/den-1
    gamma=-rho**2/(2*den)
    for kind,c in [('paper',gamma),('Taylor',gamma/den**2)]:
        p={g:c,a:0,b:beta}
        H=-3*beta**2/(4*c)
        for sign in [-1,1]:
            X=sign*s.sqrt(-3*beta/c)
            f=kind+key+str(sign)
            zero('root '+f,K.subs(p).subs(x,X))
            zero('depth '+f,U.subs(p).subs(x,X)+H)
            test('stable '+f,s.diff(K,x).subs(p).subs(x,X)<0)
        zero(kind+' height '+key,H-(expected if kind=='paper' else expected*den**2))
test('Taylor corrected comparison',Q(5,8)*Q(9,25)>Q(5,24)*Q(16,25))
test('Eq31 mismatch',Q(144**1,192)*12/9==1 and U.subs({g:-3,b:1,a:0,x:1})==-Q(1,4))
zero('weak correlation limit',s.limit(3*(1-d)/(2*d*(1+d)),d,1))


payload = dict(problem_id='bayesian-decision-making-shapes-phenotypic-03390e28030312', source_xml_sha256='45affd3543ae6833db4759af6854c834f6efe1d4a1e5b26d1d7c93629b883516',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
