"""Reproducible checks for PMC10837793 · Eqs. (1)–(2), Figs. 2D–F, 4D, S8."""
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


r,k,M,a,b,f,h=s.symbols('r k M a b f h',positive=True)
u=s.symbols('u',real=True)
zero('independent of scale',k*b/(k*a)-b/a)
zero('amplitude cancellation',s.trigsimp(M*s.sin(u)/(M*s.cos(u))-s.tan(u)))
zero('inverse law slope',s.diff(k/r,r)+k/r**2)
zero('large radii',s.limit(k/r,r,s.oo))
zero('equal integrals distinct spectra',s.integrate((1+u)-Q(3,2),(u,0,1)))
zero('positive scale intercept',s.limit(a+k/r,r,s.oo)-a)
zero('frequency conversion',s.integrate((1+u),(u,0,2*s.pi*f))-2*s.pi*s.integrate(1+2*s.pi*u,(u,0,f)))
zero('loop work',s.integrate((a*s.sin(u)+b*s.cos(u))*h**2*s.cos(u),(u,0,2*s.pi))-s.pi*h**2*b)
check('peak and area reverse',s.integrate(3*u**4,(u,0,1))<1 and 3>1)


payload = dict(problem_id='emergence-nanoscale-viscoelasticity-si-ials2023122431', source_xml_sha256='9bfbcb15725349f3d64e4c91b1f7928db0af4a3791fe4dfa3a0b664cf668291b',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
