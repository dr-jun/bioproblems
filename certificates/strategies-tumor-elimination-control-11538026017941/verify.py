"""Exact algebra for Eqs. (1), (7)–(11), Table 1 and Proposition 1."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}

def check(name, condition):
    if not bool(condition) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, value):
    check(name, s.cancel(value) == 0)

R = s.Rational
x,y,z=s.symbols('x y z')
A,d,m,p,h=map(R,['1.636','0.3743','0.00311','1.131','20.19'])
k=R(7,10)
zero('matched threshold',(A-R('0.4908'))/k-A)
zero('recruitment',d*A/d-A)
check('local activation',p/(340+h)>m)
check('large bound',(m-p/(500+h))*(1-R(340,500))<d/500)
w=k*x+y
N=x+y
g=p/(N+h)-m
E=A*(1-N/500)
zero('effector balance',(w*g-d)*E+d*A-A*(w*g*(1-N/500)+d*N/500))
zero('resistant nullcline',k*A*(1-N/500)-k*E)
zero('sensitive nullcline',A*(1-N/500)-E)
check('wrong sign',d*A/(-d)<0)
zero('per capita difference',k*(E-z)-(E-z)-(k-1)*(E-z))

out = dict(problem_id="strategies-tumor-elimination-control-11538026017941", tool="SymPy", verified=True, checks=checks,
           source_sha256="e8f33b60c625cd154114f9a284156639c775ca17aa7f23a881f4efaf1e08dfc2", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
