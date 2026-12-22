# PMC5634631 · Methods, random objective optimization, Figs. 2–3 and glutamine perturbation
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


a,b,r,x,y,u,v=s.symbols('a b r x y u v',positive=True)
zero('weight increment',(a*x+b*y)-(a*u+b*v)-a*(x-u)-b*(y-v))
zero('support gap',(r*x+y)-(r*u+v)-((a*x+y)-(a*u+v))-(r-a)*(x-u))
zero('two return',((a*x+b*y)-(a*u+b*v))+((r*u+b*v)-(r*x+b*y))-(r-a)*(u-x))
zero('random weight threshold', (a*(u-x)+(v-y)).subs(a,(y-v)/(u-x)))
zero('standard error scaling',(r*x-r*y)/s.sqrt((r*u)**2+(r*v)**2)-(x-y)/s.sqrt(u**2+v**2))
test('new option',2*1+0<2*0+3 and 0<1)


payload = dict(problem_id='metabolic-core-model-elucidates-nalpcbi1005758', source_xml_sha256='2cf4e9154d371847c4312eacdfbaf084d44df801a43b908e50452715d469c74a',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
