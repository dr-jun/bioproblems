# PMC7383345 · Tumor volume-doubling rates, Eq. (1), hypothetical rate at birth, limitations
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


N,T,U,Y,Z,a,b,r,n,q=s.symbols('N T U Y Z a b r n q')
D=N*U-T**2
m=(N*Z-T*Y)/D
c=(Y-T*m)/N
zero('normal one',N*c+T*m-Y)
zero('normal two',T*c+U*m-Z)
zero('time translation',m.subs({T:T+N*q,U:U+2*q*T+N*q**2,Z:Z+q*Y},simultaneous=True)-m)
zero('log-volume units',m.subs({Y:Y+N*q,Z:Z+q*T},simultaneous=True)-m)
zero('earlier rate',r/(a-b)-r/a-r*b/(a*(a-b)))
zero('step',m.subs({N:2,T:1,U:1,Y:3,Z:2})-1)
test('literal failure',1-1**2==0 and 2-1**2==1)
zero('three diameters',s.log(1000,2).expand(log=True)-3*s.log(10,2))


payload = dict(problem_id='tumor-volume-kinetic-analyses-15520204652767', source_xml_sha256='abfa0b2044ec2bdf189ead3f5d581fd72a9c034403a3dbe55cda22ef06ccd4e8',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
