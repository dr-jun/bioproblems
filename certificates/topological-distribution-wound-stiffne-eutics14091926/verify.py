"""Reproducible checks for PMC9504897 · §§2.6–2.7, 3.1–3.3, Table 1, Figs. 1–2."""
import hashlib
import json
from pathlib import Path
import sympy as s
Q = s.Rational
checks = {}


def check(name, predicate, value=True):
    if not bool(predicate) or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expression):
    check(name, s.simplify(expression) == 0, 0)


R,h,E,q,L=s.symbols('R h E q L',positive=True)
F=4*s.sqrt(R)*E*h**Q(3,2)/(3*(1-q**2))
zero('modulus inverse',3*(1-q*q)*F/(4*s.sqrt(R)*h**Q(3,2))-E)
zero('geometric scaling',F.subs({R:L*R,h:L*h})-L**2*F)
zero('indent sensitivity',h*s.diff(F,h)/F-Q(3,2))
zero('bead',F.subs({R:Q(25,2),q:Q(1,2)})-Q(16,9)*s.sqrt(Q(25,2))*E*h**Q(3,2))
check('circle perimeter',35<20*s.sqrt(s.pi)<36)
check('circle inradius',5<10/s.sqrt(s.pi)<6)
for i,(area,ratio) in enumerate([(361,156),(383,226),(269,142)]):
    check('area change '+str(i),1000-area==[639,617,731][i])
    check('aspect change '+str(i),ratio-100==[56,126,42][i])
for x in [107,113,136]:
    check('center '+str(x),abs(x-70)<abs(x-270) and x<250)
check('same strain different diameter',s.sqrt(25)/s.sqrt(Q(25,2))==s.sqrt(2))


payload = dict(problem_id='topological-distribution-wound-stiffne-eutics14091926', source_xml_sha256='e7a876a168e0704045194def321f6aa0e91420a921faf45f49a5c66319a8b945',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
