"""Reproducible checks for PMC3156562 · §§1.2, 2.3, 3.1, Tables 1–5."""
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


rows=[([91,134,189,281],[76,114,164,171]),([94,134,184,282],[78,114,165,173]),([91,135,188,283],[74,113,164,172]),([94,136,185,283],[77,115,169,181])]
for idx,(m,d) in enumerate(rows):
    g=lambda a:sum(t*t for t in a[:3])-a[3]**2
    # Integer units 0.005 mm, maximizing the second-moment residual over rounding boxes.
    high=lambda a:[2*t+(1 if j<3 else -1) for j,t in enumerate(a)]
    U,V=g(high(m)),g(high(d))
    check(f'axis bounds {idx}',max(m[:3])*2+1<500<2*m[3]-1)
    check(f'second moment residual {idx}',g(m)+g(d)<0,g(m)+g(d))
    check(f'maximum after rounding {idx}',V>0 and ((U+V<0)==(idx>0)),(U,V,U+V))
    check(f'triangle lower {idx}',sum(t*t for t in m[:3])<=m[3]**2)
times=[[4,9,4,3,4,2,21,3,9,2,4,5,4,3],[8,22,6,4,11,3,30,4,60,3,10,12,6,5],[17,52,19,22,13,11,87,11,61,14,31,30,26,17]]
for i,a in enumerate(times):
    check('arithmetic means '+str(i),abs(Q(sum(a),14)-[6,13,29][i])<=Q(1,2),Q(sum(a),14))
check('individual fastest',all(0<x<y<z<100 for x,y,z in zip(*times)))
check('ratio of times',Q(34,950)!=Q(6,100))
check('volume limits',max([19,24,22,31,36,30])==36 and max([5,7,4,5,8,5])==8)
a,b,c,x,y,z=s.symbols('a b c x y z',real=True)
zero('second moment identity',(a+x)**2+(b+y)**2+(c+z)**2-((a*a+b*b+c*c)+2*(a*x+b*y+c*z)+x*x+y*y+z*z))


payload = dict(problem_id='efficient-biomechanical-deformable-image-reg-03191555615005', source_xml_sha256='538fe63b336483e3bb455d7d749640fc388a14864b4d883578138e35fcff04dd',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
