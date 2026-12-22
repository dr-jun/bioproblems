# PMC12806070 · Eqs. (1)–(5), Figs. 4B–D and 5B, ΔC paragraph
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


x,g,z,a,b,w,t=s.symbols('x g z a b w t',positive=True)
H=(1+Q(28,3)*x**2)/(1+x**2)
f=g*H-x
v={x:Q(1,2),g:Q(3,16)}
zero('fixed',f.subs(v))
zero('double root',s.diff(f,x).subs(v))
zero('curvature',s.diff(f,x,2).subs(v)-Q(2,5))
zero('unfolding',s.diff(f,g).subs(v)-Q(8,3))
zero('polynomial',(1+x**2)*f.subs(g,Q(3,16))+(x-Q(1,2))**2*(x-Q(3,4)))
A=s.Matrix([[-a,-w],[w,-a]])
zero('stationary covariance',sum((A+A.T+2*a*s.eye(2))**2))
zero('lag asymmetry',(s.exp(-a*t)*s.sin(w*t)-(-s.exp(-a*t)*s.sin(w*t)))**2-4*s.exp(-2*a*t)*s.sin(w*t)**2)
zero('lead of onset',Q('0.7775')-Q('0.5775')-Q(1,5))


payload = dict(problem_id='identifying-early-warning-signals-cancer-oi101002qub281', source_xml_sha256='77b506c0178f62485f9cd03866e2f57433047f9ba0f9d41e324ea32b3b59055c',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
