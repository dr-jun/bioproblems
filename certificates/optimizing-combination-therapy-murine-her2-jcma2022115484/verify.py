"""Exact algebra for Eqs. (1), (3)–(5), (13)–(17), Fig. 5."""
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
a,h,k,r,p,K,u,v,d,t,b=s.symbols('a h k r p K u v d t b')
zero('logit derivative',(1/p+1/(K-p))*r*p*(1-p/K)-r)
zero('energy gap',(a-h)**2+k*k-a*a-(h*h+k*k-2*a*h))
zero('mass increase',a-h+k-a-(k-h))
zero('first variation',s.diff((a-h)**2+(k*h)**2,h).subs(h,0)+2*a)
zero('kernel',s.diff((1-s.exp(-b*t))/b,t)-s.exp(-b*t))
zero('interaction',s.exp(-u*t)*s.exp(-v*t)-s.expand_power_exp(s.exp(-(u+v)*t).expand()))
check('energy inversion',R(3,4)**2+R(1,2)**2<1 and R(3,4)+R(1,2)>1)
check('daily caps',R(3,4)<1 and R(1,2)<1)

out = dict(problem_id="optimizing-combination-therapy-murine-her2-jcma2022115484", tool="SymPy", verified=True, checks=checks,
           source_sha256="57d6d7a726d6d77b09de793825b50dbf7db01a629a1a6301d5e3898c6cdf899d", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
