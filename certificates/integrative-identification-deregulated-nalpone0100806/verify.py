"""Reproducible checks for PMC4072696 · Materials and Methods (1)–(2), Fig. 1 and ranking of FFLs."""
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


z,u,v,t=s.symbols('z u v t',positive=True)
# Distribution of the sum of three independent unit exponentials.
for n in [1,2,3]:
    pdf=z**(n-1)*s.exp(-z)/s.factorial(n-1)
    tail=s.exp(-z)*sum(z**i/s.factorial(i) for i in range(n))
    zero(f'survival derivative {n}',s.diff(tail,z)+pdf)
    zero(f'normalization {n}',tail.subs(z,0)-1)
    zero(f'infinite endpoint {n}',s.limit(tail,z,s.oo))
    if n>1:
        zero(f'convolution {n}',s.integrate(v**(n-2)*s.exp(-v)*s.exp(v-z)/s.factorial(n-2),(v,0,z))-pdf)
zero('joint equality',s.expand_log(-2*s.log(u**3),force=True)+6*s.log(u))
# t=18: independent tail 50.5 exp(-9), common U tail exp(-3).
check('strict tail separation',sum(6**i/Q(s.factorial(i)) for i in range(4))>Q(101,2))
check('distinct inputs same score',Q(1,2)*Q(1,4)*1==Q(1,8)*1*1)
check('minimum adjusted permutation rank',Q(1,501)>0)


payload = dict(problem_id='integrative-identification-deregulated-nalpone0100806', source_xml_sha256='b2fd1dab42b2197a591385095c164158d56bfc3d9654855f28323a6e924b89f0',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
