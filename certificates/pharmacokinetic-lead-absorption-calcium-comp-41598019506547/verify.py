# PMC6775169 · Model, five compartment balances and selectivity ξ, Results Figs. 4–7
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


a,p,c,B,z,x,k=s.symbols('a p c B z x k',positive=True)
D=p+(c-p)*z
h=(1-z)*D
G=p*(1-z)*s.exp(a*z)/D
zero('fold derivative',s.diff(G,z)*D**2/(p*s.exp(a*z))-a*h+c)
zero('selectivity eliminated', (1-G*s.exp(-a*z))*p*(1-z)-z*c*G*s.exp(-a*z))
zero('turning value',h.subs(z,(c-2*p)/(2*(c-p)))-c**2/(4*(c-p)))
zero('positive slope of xi',s.diff(1-B*s.exp(-a*x),x)-B*a*s.exp(-a*x))
zero('renal slope',s.diff(s.exp(-k*x),x)+k*s.exp(-k*x))
r=G.subs({p:1,c:10,a:5})
for j,q in enumerate([0,Q(1,6),Q(2,3),1]):
    val=r.subs(z,q)
    test('crossing '+str(j), (val>Q(4,5)) if j%2==0 else (val<Q(4,5)),val)


payload = dict(problem_id='pharmacokinetic-lead-absorption-calcium-comp-41598019506547', source_xml_sha256='54f8101868e912ab88abea44da62d3df347c682448b32e984b556e755921d259',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
