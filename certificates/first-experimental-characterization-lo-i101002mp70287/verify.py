# PMC12860524 · FLASH ionization chamber Eqs. (1)–(8), Table 1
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


x,d,T,P,V,c,h,q,m,z=s.symbols('x d T P V c h q m z',positive=True)
E=V/d+c*(x-d/2)
zero('voltage',s.integrate(E,(x,0,d))-V)
zero('Poisson field',s.diff(E,x)-c)
zero('zero field boundary',E.subs(x,0).subs(c,2*V/d**2))
zero('pressure scale',(T/z)*(m/P)*(z/T)*(P/m)-1)
zero('normalized gain',(h*q)*m/(h*z)-q*m/z)
zero('ratio',(h*q)/(h*z)-q/z)
zero('collection ratio',q/(m*d)/(z/(m*T))-q*T/(z*d))
zero('unequal efficiency',Q('3.92')*Q(1,2)-Q('1.96'))


payload = dict(problem_id='first-experimental-characterization-lo-i101002mp70287', source_xml_sha256='ef2545b9d5af58266850d3cfe626d4d69d0984e4d857cb683eefee12b06a2976',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
