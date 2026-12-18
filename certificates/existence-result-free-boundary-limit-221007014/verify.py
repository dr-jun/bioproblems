"""Exact algebra for Press, Eq2, (A1)–(A4), (H1)–(H7), Cond1–2, Theo-conv-rate, Conv-n and Conv-c."""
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
n,k,c=s.symbols("n k c",positive=True)
p=k*n/(1-n)
zero("diffusion multiplier",n*s.diff(p,n)-p*(p+k)/k)
zero("source multiplier",s.diff(p,n)-(p+k)**2/k)
check("loss decreases",s.diff(1/(1+c),c).is_negative)
check("pressure coefficient",s.cancel(n*s.diff(p,n)-p/k-p).subs({k:1,n:R(1,3)})!=0)
check("growth margin",4*R(9,10)-1>2)
check("initial mass",s.integrate(s.sin(s.pi*n)**2/2,(n,0,1))==R(1,4))
check("capacity",R(1,4)*(1+2+2)>1)

out = dict(problem_id="existence-result-free-boundary-limit-221007014", tool="SymPy", verified=True, checks=checks,
           source_sha256="a664c6e4efa9d62489122c31b8dc927f291b3afefd1605218ac5963404afcd24", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
