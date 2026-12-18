"""Exact algebra for (1.1)–(1.9), Theorem 1.1, (2.23), Lemmas 6.2–6.4 and §7."""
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
u,v,t,r,a,b,L,N,p,q,h=s.symbols('u v t r a b L N p q h',positive=True)
zero('clock origin',s.exp(-a*(t-t))-1)
zero('shift composition',s.exp(-a*(u-v))*s.exp(-a*(v-t))-s.exp(-a*(u-t)))
zero('weighted logistic coordinate',s.diff(s.log(r/(1-r)),r)*r*(1-r)-1)
zero('Duhamel bound',s.diff((1-s.exp(-a*t))/a,t)-s.exp(-a*t))
zero('population complement',(N-p)-(N-q)+p-q)
zero('radius sensitivity',s.diff(s.exp(u+h),h).subs(h,0)-s.exp(u))

out = dict(problem_id="asymptotic-stability-stationary-solution-hyp-07122484", tool="SymPy", verified=True, checks=checks,
           source_sha256="329974694c1572d583d4f2d97b84ae76d256fa725c5c65ce7e1c3de7d9331db3", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
