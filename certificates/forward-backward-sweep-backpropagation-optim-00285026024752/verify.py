"""Exact algebra for Eqs. (11)–(15), (19)–(22) and Theorem 1."""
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
t,w,b,v,d,u=s.symbols('t w b v d u',real=True)
sig=lambda x:1/(1+s.exp(-x))
nn=sig(v*sig(w*t+b)+d)
pt={w:0,b:0,v:0,d:0}
zero('constant',nn.subs(pt)-R(1,2))
for a in pt:zero('gradient '+str(a),s.integrate(s.diff((nn-t)**2,a).subs(pt),(t,0,1)))
zero('Hamiltonian residual',s.diff((u-t)**2,u).subs({u:R(1,2),t:R(1,4)})-R(1,2))
zero('strict cost gap',s.integrate((nn.subs(pt)-t)**2,(t,0,1))-R(1,12))
zero('missing test',s.integrate((1-2*t)**2,(t,0,1))-R(1,3))

out = dict(problem_id="forward-backward-sweep-backpropagation-optim-00285026024752", tool="SymPy", verified=True, checks=checks,
           source_sha256="1691fd64cdd2877dddb1f3b046c9048d25013df4a2831784c9a6c54af58a1795", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
