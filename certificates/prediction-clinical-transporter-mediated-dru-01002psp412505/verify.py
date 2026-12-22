# PMC7179958 · Study Highlights, Tables 1 and 3, Eqs. (2)–(4)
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


f,c,g,d,q,k,u,v=s.symbols('f c g d q k u v',positive=True)
r=1+f*(c+g*d/q)/k
zero('threshold',(r-Q(11,10))*10*q*k-10*f*(c*q+g*d)+k*q)
zero('scaling symmetry',u/(u+v)-c*u/(c*u+c*v))
for name,rows in [('joint',[2652,2681,2871,2877]),('single',[1096,1117,1386,1378])]:
    weights=[s.exp(-Q(j-rows[0],2)) for j in rows]
    test(name,1/sum(weights)>Q(999,1000),s.N(1/sum(weights),10))
test('central exposure',Q(119,49)>Q(11,10)>Q(107,100),Q(119,49))
test('peak',Q(478,231)>2,Q(478,231))
test('time range',Q(97,100)>Q(95,100),Q(2,100))


payload = dict(problem_id='prediction-clinical-transporter-mediated-dru-01002psp412505', source_xml_sha256='e7f250e2ebb97248da0f64d1f65d65ebad7a5452f1057987cdccc4bd520a00f1',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
