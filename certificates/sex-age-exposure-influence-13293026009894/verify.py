# PMC13589867 · Eqs. (1)–(8), thyroid peak 18–24 h and biexponential decay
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


t, a, b, u, v, h, m, r, y = s.symbols('t a b u v h m r y',positive=True)
curve=a*s.exp(-u*t)+b*s.exp(-v*t)
prim=-a*s.exp(-u*t)/u-b*s.exp(-v*t)/v
zero('antiderivative',prim.diff(t)-curve)
zero('infinite tail',s.limit(prim,t,s.oo)-prim.subs(t,0)-a/u-b/v)
zero('finite tail',prim.subs(t,h)-prim.subs(t,0)-a*(1-s.exp(-u*h))/u-b*(1-s.exp(-v*h))/v)
zero('rising linear segment',s.integrate(a+t*(b-a)/h,(t,0,h))-h*(a+b)/2)
zero('degenerate rates',(a/u+b/v).subs(v,u)-(a+b)/u)
zero('peak matched mono tail excess',a/u+b/v-(a+b)**2/(a*u+b*v)-a*b*(u-v)**2/(u*v*(a*u+b*v)))
zero('normalization',m*r*(100*y/(m*r))/100-y)
zero('blood line',Q(6,100)*300+Q(77,100)-Q(1877,100))
zero('source-target difference', a*r/m-b*y/h-((a-b)*r/m+b*(r-y)/m+b*y*(h-m)/(m*h)))


payload = dict(problem_id='sex-age-exposure-influence-13293026009894', source_xml_sha256='b8c81be4040fbf92552ade62205aba1c07bc9ba34b8d2cada8c236b89d3f388f',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
