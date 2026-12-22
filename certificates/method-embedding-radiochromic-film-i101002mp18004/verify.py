# PMC12340475 · Materials and methods, calibration equation and pixel-wise conversion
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


a,b,c,x,y,h=s.symbols('A B C x y h')
g=a/(x+c)+b
zero('inverse',a/(g-b)-c-x)
zero('slope',s.diff(g,x)+a/(x+c)**2)
zero('difference',g-g.subs(x,y)-a*(y-x)/(x+c)/(y+c))
zero('error',a/(y+h-b)-a/(y-b)+a*h/(y-b)/(y+h-b))
zero('common bias',(a+h)-(b+h)-(a-b))
zero('equal channels',(a-c)-(b-c)-(a-b))
zero('three standards',(g.subs(x,0)-g.subs(x,1))/(g.subs(x,1)-g.subs(x,2))-(c+2)/c)


payload = dict(problem_id='method-embedding-radiochromic-film-i101002mp18004', source_xml_sha256='fd5affcc66a901f195a13043b9205035699a243059bec3defdbc4a0df673a72b',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
