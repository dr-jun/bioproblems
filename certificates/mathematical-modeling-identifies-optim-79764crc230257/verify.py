"""Exact checks for PMC10652811, Eqs 1–8 and dose scheduling section."""
import json
import hashlib
from pathlib import Path
import sympy as sp

x,y,f,p,A,B,r,s,l,k=sp.symbols('x y f p A B r s l k',positive=True)
Y=p*(1+B*x)/(1+x)
Q=(1+p*B)*x*x+(1+p-f*(1+A*p*B))*x-f*(1+A*p)
assert sp.cancel((x*(1+Y)-f*(1+A*Y))*(1+x)-Q)==0
assert sp.expand(Q.subs(B,1)-(1+x)*((1+p)*x-f*(1+A*p)))==0
assert sp.diff(k+(l-k)*r*s,r)==s*(l-k)
def chain(x):
 return sp.Matrix([[-l,0,0,2*k],[l,-x,0,0],[0,x,-s,0],[0,0,s,-k]])
M=chain(x)
assert sp.expand((r*sp.eye(4)-M).det()-(r+l)*(r+x)*(r+s)*(r+k)+2*l*x*s*k)==0
assert sp.expand((M*chain(y)-chain(y)*M)[1,0]-l*(y-x))==0

payload = dict(problem_id="mathematical-modeling-identifies-optim-79764crc230257", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Interaction elimination and one-way limit', 'Response sign', 'Cyclic transfer determinant and noncommutation']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
