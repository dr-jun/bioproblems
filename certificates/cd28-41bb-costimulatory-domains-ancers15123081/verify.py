"""Reproducible checks for PMC10295952 · §2.8, Eqs. (1)–(4), Figs. 3, S1–S2."""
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


u,a,b,f,g,S=s.symbols('u a b f g S',positive=True)
H=f*a*S*s.sqrt(a)*u**3/((1+a*u**2)*s.sqrt(1+a*S**2*u**2))+g*b*u**2/(1+b*u**2)
expansion=s.series(H,u,0,6).removeO().expand()
for n,v in [(2,g*b),(3,f*S*a**Q(3,2)),(4,-g*b*b),(5,-f*S*a**Q(5,2)*(1+S*S/2))]:
    zero('coefficient '+str(n),expansion.coeff(u,n)-v)
A,B,C=[expansion.coeff(u,n) for n in (2,3,4)]
zero('recover membrane time',-C/A-b)
zero('recover membrane weight',-A*A/C-g)
zero('recover free weight',B/(S*a**Q(3,2))-f)
zero('absent membrane term',s.diff(H.subs(g,0),b))
T,t,d=s.symbols('T t d',positive=True)
R=T*s.exp(-d/t)/(1-T)
zero('triplet amplitude',R.subs(d,0)/(1+R.subs(d,0))-T)
zero('triplet lifetime',-R/s.diff(R,d)-t)
zero('calibrated coefficient',4*325*a/(4*b)-325*a/b)


payload = dict(problem_id='cd28-41bb-costimulatory-domains-ancers15123081', source_xml_sha256='529f4813637098a64e8abb32ed09756040160517afebb2198b2f1023c4e49b7f',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
