# PMC9604284 · §2.3.2, Figs. 5–6 and Eqs. (1)–(3)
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


a,b=s.symbols('a b',positive=True)
zero('ratio loss',1-(a-b)/(a+b)-2*b/(a+b))
for u,v in [(31,9),(29,21),(1,1)]:
    for sig in [-1,1]:
        path=[0,sig*u,sig*(u-v)]
        length=sum(abs(x-y) for x,y in zip(path,path[1:]))
        test(str((u,v,sig)),Q(abs(path[-1]),length)==Q(u-v,u+v),Q(abs(path[-1]),length))
q,x,y=s.symbols('q x y')
zero('centroid null direction',(x+q+y-q)/2-(x+y)/2)
zero('circularity rescaling',4*s.pi*(a**2*x)/(a*b)**2-4*s.pi*x/b**2)


payload = dict(problem_id='quantitative-collective-migration-sing-0ijms232012372', source_xml_sha256='b62bcdbcdeaf7d2238fcc7e6d477f7b1593c33f2010c0589fb32225160ef22c8',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
