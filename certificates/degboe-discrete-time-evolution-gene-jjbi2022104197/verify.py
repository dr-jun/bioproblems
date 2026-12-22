# PMC9809132 · DEGBOE Eqs. (1)–(10), H=0.5, 0.7, 0.9 and lung cancer mutation series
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


def rho(k,h):
    return (abs(k+1)**(2*h)-2*abs(k)**(2*h)+abs(k-1)**(2*h))/2
for h in [Q(1,2),Q(7,10),Q(9,10)]:
    zero('zero '+str(h),rho(0,h)-1)
    zero('even '+str(h),rho(3,h)-rho(-3,h))
    zero('telescope '+str(h),sum(rho(i-j,h) for i in range(4) for j in range(4))-4**(2*h))
test('white diagonal',rho(1,Q(1,2))==0)
M=s.Matrix(3,3,lambda i,j:rho(i-j,Q(1,2)))
test('correct matrix',M==s.eye(3))
A=s.Matrix([[1,0,0],[2,1,0],[1,2,1]])
test('covariance rank',(A*M*A.T).det()==1)
zero('posterior',Q(1,4)*Q(2,3)/(Q(1,4)*Q(2,3)+Q(3,4)*Q(1,3))-Q(2,5))


payload = dict(problem_id='degboe-discrete-time-evolution-gene-jjbi2022104197', source_xml_sha256='45b854d7869e459401e4bf0b5800fbbb6873171651c3a4cfd8b347bf130cc04e',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
