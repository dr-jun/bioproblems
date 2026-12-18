"""Exact algebra for Eqs. (1)–(5), (8), Figs. 2–4."""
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
a,b,c,d,k,r,w,U,D,S,M,t,L=s.symbols('a b c d k r w U D S M t L')
A=s.Matrix([[-a,0,0,0],[k,-b,0,0],[0,r,-c,0],[0,0,w,-d]])
X=s.Matrix([U,D,S,M])
v=A*X
zero('first output',r*(v[0]+v[1])-r*(k-a)*(U+D)+(k-a+b)*(v[2]+c*S))
zero('second output',(A*v)[2]-r*k*(U+D)+(k+b+c)*v[2]+(k+b)*c*S)
zero('four poles',A.charpoly(L).as_expr()-(L+a)*(L+b)*(L+c)*(L+d))
zero('transfer',(L*s.eye(4)-A).inv()[3,0]-k*r*w/((L+a)*(L+b)*(L+c)*(L+d)))
zero('repeated pole',s.diff(t**3*s.exp(-a*t)/6,t)+a*t**3*s.exp(-a*t)/6-t*t*s.exp(-a*t)/2)
zero('threshold',((1+a/r)-1)*r-a)
zero('marker cancellation',(k*U-b*D)*S-D*(k*M-b*S)-k*(U*S-D*M))

out = dict(problem_id="reconciling-flux-experiments-quantitat-temcr202102020", tool="SymPy", verified=True, checks=checks,
           source_sha256="84a8c6aabdeaabf630db2ccf343d1c095487b2027702cf6ae46a2e5df25cd49d", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
