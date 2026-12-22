# PMC7160004 · Eqs. (1)–(4), PET study, Fig. 7a–c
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


A,m,d,v,w,x,y=s.symbols('A m d v w x y',positive=True)
f=lambda a,b:Q('49.7')*a/b
zero('mass scaling',f(A*w,m*w)-f(A,m))
zero('superposition',f(A+x,m)-f(A,m)-f(x,m))
zero('segment mean',(m*f(A,m)+w*f(x,w))/(m+w)-f(A+x,m+w))
zero('allocation kernel',f(A+d+x-d,m)-f(A+x,m))
test('MIRD',Q('137.85')>f(2850,1028)>Q('137.75'),f(2850,1028))
test('relative shortfall',Q('0.085')<1-Q('125.3')/f(2850,1028)<Q('0.095'))
test('split mismatch',1370+1630-2850==150)
test('rounding gap',Q('1.365')+Q('1.625')>Q('2.855'))
test('alternative mean',145<f(3000,1028)<146,f(3000,1028))


payload = dict(problem_id='personalized-dosimetry-liver-cancer-10439020024691', source_xml_sha256='e1fd77f94e3d6909b3201f980e67669d548b42af719896f6f43c68b763ba4226',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
