"""Exact checks for Two-stage SMIP, timeeq to Isign, Proposition 1 and Appendix."""
import json
import hashlib
from pathlib import Path
import sympy as sp

from itertools import product
# Index order is fixed, all products include the choices of both resources.
def earliest(n,c):
    a=[0,1]
    t=[14,13]
    u=[]
    for j in range(2):
        u.append(max([a[j],*u]+[u[i]+2+(t[i] if c[i]==c[j] else 0)
                      for i in range(j) if n[i]==n[j] or c[i]==c[j]]))
    d=[u[i]+2+t[i] for i in range(2)]
    def end(r,k):
        return max([10]+[d[i] for i in range(2) if r[i]==k])
    overtime=[end(n,k)-10 for k in range(2)]
    idle=sum(end(c,k) for k in range(2))-31
    if max(overtime)>10: return sp.oo
    return sp.Rational(sum(u)-1+8*sum(overtime)+idle,10)
q=list(product(range(2), repeat=2))
assert earliest((0,1),(0,1))==sp.Rational(97,10)
assert earliest((0,0),(0,1))==sp.Rational(59,10)
assert min(earliest(n,c) for n in q for c in q)==sp.Rational(59,10)

payload = dict(problem_id="stochastic-programming-approach-chemotherapy-a-200106806", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Ordered feasible first-available cost 97/10', 'Delayed schedule 59/10, minimum over 16 assignments']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
