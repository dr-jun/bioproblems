"""Reproducible checks for PMC6060139 · Eqs. (1)–(8), two-compartment infusion expressions, Table 1, TS1 and TS2."""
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


a,b,k,q,r,w,D,T,t=s.symbols("a b k q r w D T t",positive=True)
A=(a-k)/(w*(a-b))
B=(k-b)/(w*(a-b))
zero('residues',A+B-1/w)
zero('integral weights',A/a+B/b-k/(w*a*b))
zero('discriminant',(k+q+r)**2-4*k*r-((k-r)**2+q*(q+2*k+2*r)))
zero('rate brackets',k**2-(k+q+r)*k+k*r+k*q)
F=D/T*(1-s.exp(-a*t))/a
G=D/T*(1-s.exp(-a*T))/a*s.exp(-a*(t-T))
zero('switch',F.subs(t,T)-G.subs(t,T))
zero('infusion ODE',s.diff(F,t)+a*F-D/T)
zero('washout ODE',s.diff(G,t)+a*G)
zero('full exposure',s.integrate(F,(t,0,T))+s.integrate(G,(t,T,s.oo))-D/a)
zero('coincident rates',s.limit(A*s.exp(-a*t)+B*s.exp(-b*t),a,b)-s.exp(-b*t)*(1+(k-b)*t)/w)
zero('vanishing infusion duration',s.limit(G,T,0,dir='+')-D*s.exp(-a*t))
zero('Hill threshold',k**2/(k**2+k**2)-Q(1,2))
zero('Gompertz scaling',s.expand_log(s.log((q*w)/(k*w)),force=True)-s.log(q/k))


payload = dict(problem_id='anti-angiogenic-drug-scheduling-41598018293185', source_xml_sha256='4b9c86a2053c90f40222c3823f9c6201a1b8b574574af5f09d1826fa8ea583a3',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
