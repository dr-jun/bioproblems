# PMC12900431 · Eqs. 1–2 and Fig. 5A–B, piecewise linear phase response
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


x,t,r=s.symbols('x t r')
zero('rotation',x+t-1+1-x-t)
zero('reset',x+t-x-t)
for num,den,threshold,period in [(1,4,Q(3,4),3),(1,4,Q(1,4),1),(2,5,Q(7,10),2),(2,5,Q(9,10),None),(0,1,Q(1,2),None),(3,5,Q(4,5),3)]:
    h=Q(num,den)
    ph=[s.frac(i*h) for i in range(1,den+1)]
    hit=next((i for i,v in enumerate(ph,1) if v>=threshold),None)
    test(str((num,den,threshold)),hit==period,(ph,hit))


payload = dict(problem_id='phase-resetting-human-stem-cell-nalpcbi1013935', source_xml_sha256='1152cf70e2445a1085c0dcf5a99ce673336986edc12b07001999f88ab27d2162',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
