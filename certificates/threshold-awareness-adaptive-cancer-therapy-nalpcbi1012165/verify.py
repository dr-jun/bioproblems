"""Exact algebra for Boxes 4–6, Eqs. (2.10)–(2.15), (2.19)–(2.20), §3.2."""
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
u,v,q,p,a,b,d,t,A,B=s.symbols('u v q p a b d t A B',positive=True)
f=u/(u+v)
w=s.Matrix([a*u*(1-p),b*v*(1-p)])
drift=(w.T*s.hessian(f,[u,v])*w)[0]/2
ev={u:q*p,v:(1-q)*p}
correct=-(1-p)**2*q*(1-q)*(a-b)*(q*a+(1-q)*b)
zero('common Brownian Hessian',drift.subs(ev)-correct)
zero('diffusion',(s.Matrix([f.diff(u),f.diff(v)]).dot(w)).subs(ev)-(1-p)*q*(1-q)*(a-b))
zero('equal volatilities',correct.subs(a,b))
zero('printed drift',((1-p)**2*q*(1-q)*(b*b*(1-q)-a*a*q+a*b)).subs({q:R(1,2),p:R(1,2),a:R(3,20),b:R(3,20)})-R(9,6400))
zero('budget selector',s.diff((A+d*B)/(t+d),d)-(t*B-A)/(t+d)**2)
zero('composition drift',q*(1-q)*p-(q*p-q*q*p))
zero('competition coordinate',(-q/p)*(-p**2*q*(1-q))-p*q*q*(1-q))
zero('EGT sign' ,s.diff(1/(1+u+v),u)+1/(1+u+v)**2)

out = dict(problem_id="threshold-awareness-adaptive-cancer-therapy-nalpcbi1012165", tool="SymPy", verified=True, checks=checks,
           source_sha256="901cc31080dd7265a91d603f4fc99c00c2073d1c39be0950333f0d0dabd85ed5", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
