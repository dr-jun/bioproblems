"""Exact checks for eq:1.3, eq:3.27, conj:3.14 (Conjecture 3.17), eq:3.30, Supplement S2."""
import json
import hashlib
from pathlib import Path
import sympy as sp

n,b,k,s,a=sp.symbols('n b k s a',positive=True)
A=sp.Function('A')(n)
B=sp.Function('B')(n)
q=n-(1-n)*A-B
assert sp.simplify(sp.diff(q,n).subs(sp.diff(B,n),A)-1+(1-n)*sp.diff(A,n))==0
M=b*sp.exp(-k*A)
assert sp.simplify(sp.diff(M,n).subs(sp.diff(A,n),s*n*(1-M)/q)+k*s*n*M*(1-M)/q)==0
Ab=-a*sp.log(1-n)
Bb=a*(n+(1-n)*sp.log(1-n))
assert sp.simplify(sp.diff(Bb,n)-Ab)==0
assert sp.simplify(q.subs({A:Ab,B:Bb})-(1-a)*n)==0
assert sp.simplify(sp.diff(Ab,n).subs(a,sp.Rational(1,2))*(n/2)-n/(4*(1-n)))==0
assert sp.simplify(sp.diff(n*(1-n)*(1-M),n,2).subs({n:0,A:0,sp.diff(A,n):sp.Rational(1,2),sp.diff(A,n,2):0}).doit()-(-2*(1-b)+k*b))==0

payload = dict(problem_id="tumour-invasion-minimal-wave-speed", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Integrated flux and logarithmic ECM variable', 'Half-log barrier and endpoint curvature on the critical branch']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
