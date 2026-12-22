# PMC12356147 · Eqs. (1)–(10), (13)–(14), colorectal immune profiling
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


e,c,u,v,a,b,x,y=s.symbols('e c u v a b x y')
g=lambda r:e*c+(1-e)*r
zero('contrast',g(u)-g(v)-(1-e)*(u-v))
zero('residual',g(u).subs(u,(x-e*c)/(1-e))-x)
zero('normalization',e+(1-e)*x+(1-e)*(1-x)-1)
zero('second representation',g(u).subs({u:0,c:Q(1,2),e:Q(1,2)})-Q(1,4))
zero('second group',g(v).subs({v:1,c:Q(1,2),e:Q(1,2)})-Q(3,4))
zero('prior mean',(a/(a+b))+(b/(a+b))-1)
zero('shared sensitivity',s.diff(g(u)-g(v),e)+u-v)


payload = dict(problem_id='immune-profiling-among-colorectal-45920242427936', source_xml_sha256='836ac70fcf8fb9d2312ccc2278869634ccc880b6d512f9c3004f5ce389f1b379',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
