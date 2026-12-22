"""Reproducible checks for PMC7736450 · Quality-volume histogram, Eqs. (1)–(2), Fig. 2, Supplement 2."""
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


a,b,x=s.symbols("a b x",positive=True)
def w(z):
    return max(0,min(1,Q(z-10,30),Q(200-z,80)))
def weight(v,t):
    return 1 if min(v,t)<40 and max(v,t)>120 else max(w(v),w(t))
for i,k in [(9,0),(10,0),(25,Q(1,2)),(40,1),(120,1),(160,Q(1,2)),(200,0),(201,0)]:
    check(f"knot {i}",w(i)==k,w(i))
check("extreme rule",weight(1,201)==1)
check("zero denominator",weight(9,8)==0)
check("two nonzero weights",weight(50,100)==weight(100,50)==1)
zero("signed cancellation",s.log(2)+s.log(Q(1,2)))
zero("absolute mismatch",(s.log(2)-s.log(Q(1,2)))/2-s.log(2))
zero("pair median interval",(x-a)+(b-x)-(b-a))
zero("scaled inverse",s.expand_log(s.log(a/(b*x)),force=True)-s.log(a)+s.log(b)+s.log(x))


payload = dict(problem_id='combined-quality-dose-volume-40658020003454', source_xml_sha256='b5512e84234043c67621a9e8ccded7c467eb994fc4caf726150ef99bd9b18d9f',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
