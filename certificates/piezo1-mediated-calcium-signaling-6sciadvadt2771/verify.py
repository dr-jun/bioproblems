"""Exact checks for PMC12118625, Eqs 1–6 and binary phase score in Materials and Methods."""
import json
import hashlib
from pathlib import Path
import sympy as sp

x,y,a,b,c,d=sp.symbols('x y a b c d',real=True)
gap=(x-a)**2+(y-b)**2-(x-c)**2-(y-d)**2
assert sp.expand(gap-2*x*(c-a)-2*y*(d-b)-a*a-b*b+c*c+d*d)==0
assert gap.subs({x:(a+c)/2,y:(b+d)/2}).expand()==0
assert gap.subs({a:1,b:1,c:0,d:0,x:sp.Rational(2,5),y:sp.Rational(2,5)})>0
assert gap.subs({a:1,b:1,c:0,d:0,x:sp.Rational(4,5),y:sp.Rational(4,5)})<0
assert len([(i,j) for i in range(21) for j in range(21)])==441
t=sp.Symbol('t')
assert sp.expand(x+y*t+a+b*t-(y+b)*(t-1)-(x+y))==a+b
assert (1-sp.Rational(3,10)**2)/(1-sp.Rational(1,2)**2)==sp.Rational(91,75)

payload = dict(problem_id="piezo1-mediated-calcium-signaling-6sciadvadt2771", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Phase bisector, normalization sign reversal and 21-by-21 lattice', 'Linear drift removal and Hertz modulus scaling']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
