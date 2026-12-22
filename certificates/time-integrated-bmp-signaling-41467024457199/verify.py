"""Reproducible checks for PMC10874454 · Figs. 4–6, Supplementary Note 1, Eqs. (1)–(5)."""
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


a,t,u,b,l,H=s.symbols("a t u b l H", positive=True)
weighted=s.integrate(u*s.exp(-a*(t-u)),(u,0,t))
zero("ramp derivative",s.diff(weighted,t)+a*weighted-t)
wrong=t*(1-s.exp(-a*t))/a
zero("dummy variable residual",s.diff(wrong,t)+a*wrong-t-(1-s.exp(-a*t))/a)
zero("zero decay limit",s.limit(weighted,a,0)-t**2/2)
late=H*(1-s.exp(-a*t))/a
early=s.exp(-a*t)*late
zero("pulse difference",late-early-H*(1-s.exp(-a*t))**2/a)
zero("equal area alpha zero",s.limit(late-early,a,0))
zero("recovered decay",(s.diff(early,t)+a*early)-H*s.exp(-2*a*t))
for k,j in [(2660,3995),(2730,7020)]:
    v=1/(1+Q(j,k)**4)
    check(f"Eq 4 threshold {j}",v<Q(1,2),v)
for r in [Q(363,10000),Q(105,1000)]:
    check(f"half life {r}",6<s.N(s.log(2)/r)<20,s.log(2)/r)
S,I=s.symbols("S I",positive=True)
prod=Q(532,10000)+Q(645,10000)*S**4/(Q(765,1000)**4+S**4)
rhs=(prod-Q(392,10000)*u)/(1+(I/Q(273,1000))**2)-Q(105,1000)*S
check("Eq 5 unit-input lower face",rhs.subs({S:0,I:0,u:1})>0)


payload = dict(problem_id='time-integrated-bmp-signaling-41467024457199', source_xml_sha256='986102f8ab19e10ba9ea4e409e5d19f6a3405a87ab5e1aefbb771bac762a3728',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
