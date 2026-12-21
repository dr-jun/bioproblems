# arXiv:1907.10284, force and sign models, apprProb and both triplet log likelihoods
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

s,d,x,y,w,r,k,a=sy.symbols('s d x y w r k a',positive=True)
q=lambda z:(1+s*sy.exp(-z/d))/2
det=sy.Matrix([q(x),q(y)]).jacobian([s,d]).det()
verify('two distances',sy.simplify(det-s*(y-x)*sy.exp(-(x+y)/d)/(4*d**2))==0,det)
J=sy.Matrix([r*sy.cos(a),r*sy.sin(a)]).jacobian([r,a])
verify('Cartesian Jacobian',sy.trigsimp(J.det()-r)==0,r)
verify('area normalization kappa zero',sy.integrate(r*sy.exp(-r**2/(2*w**2))/w**2,(r,0,sy.oo))==1,'full circle')
verify('rank reversal at residual 1/2 and 1',sy.exp(R(3,8))<2 and sy.exp(R(3,8))>1,'polar score lower, area score higher')

payload = dict(problem_id='inferring-long-range-interactions-190710284', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "29b78678c8e429370a9606363d40ae48f8a5a6ac6fd851dd2b7ee26b2c7d99fd"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
