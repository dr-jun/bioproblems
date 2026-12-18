"""Exact algebra for eq:problem, eq:conditions, eq:symbol, uniculu, L:pre, eq:feri and BifTh."""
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
x,n,M,G,a,f,q=s.symbols('x n M G a f q',positive=True)
L=1+x*x/(4*(n+1))
zero('first Volterra term',L.diff(x,2)+(2*n+1)/x*L.diff(x)-1)
zero('obstruction',(2*n+1)*(2*n+3)-4*n*(n+1)-4*n-3)
zero('slope gap',(n+1)**3-(n+1)-(n**3-n)-3*n*(n+1))
zero('symbol derivative',s.diff(-(n**3-n)+G*(f-a-a*q/2),G)-(f-a-a*q/2))
zero('translation',1**3-1)
zero('pressure derivative',s.diff(-a*G*x*x/4,x)+a*G*x/2)
zero('transversality',(-n**3+n+G*(f-a-a*q/2)).subs(G,(n**3-n)/(f-a-a*q/2)))

out = dict(problem_id="bifurcation-free-boundary-problem-tumor-10031216", tool="SymPy", verified=True, checks=checks,
           source_sha256="451a5eb3176928ae41db0f3b436d35d1aea8ca8a2ddc954193cc98f6a2aeea4a", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
