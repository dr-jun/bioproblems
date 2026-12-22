# PMC12424905 · Methods, Therapeutic bottleneck and evolutionary fitness likelihood calculation, Fig. S3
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


k,n,D=s.symbols('k n D',positive=True)
ell=k*s.log(n)/2-n*D
zero('leading score',s.diff(ell,n)-k/(2*n)+D)
zero('leading curvature',-s.diff(ell,n,2)-k/(2*n**2))
zero('reciprocal information',1/(-s.diff(ell,n,2))-2*n**2/k)
p=16*(k+1)*(3*k+3)*(3*k+2)*(3*k+1)
q=(4*k+4)*(4*k+3)*(4*k+2)*(4*k+1)
zero('exact adjacent ratio',p-q-8*(k+1)*(22*k**3+60*k**2+44*k+9))
zero('first ratio',s.binomial(8,6)/256-s.binomial(4,3)/16*q.subs(k,1)/p.subs(k,1))
div=Q(3,4)*s.log(3)-s.log(2)
zero('KL expression',s.expand_log(Q(3,4)*s.log(Q(3,2))+Q(1,4)*s.log(Q(1,2)),force=True)-div)
def lower(z):
    r=(z-1)/(z+1)
    return 2*sum(r**(2*i+1)/(2*i+1) for i in range(5))
def upper(z):
    r=(z-1)/(z+1)
    return lower(z)+2*r**11/(11*(1-r*r))
test('KL above 1/8',Q(3,4)*lower(Q(3))-upper(Q(2))>Q(1,8))
test('KL below 1/6',Q(3,4)*upper(Q(3))-lower(Q(2))<Q(1,6))


payload = dict(problem_id='clonal-hematopoiesis-dynamics-evolutio-25082725334581', source_xml_sha256='178565f62bce3dfad85d5a29cb01a0a067d9163731aaa03201751352cf8debb9',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
