# PMC10703000, Eqs. 2.1–2.2, hypoxia and combination treatment model
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

k,b,a,m,T,V,c,d=sy.symbols('k b a m T V c d',positive=True)
F=sy.Matrix([(k-b*V)*T,a*(1-V)-m*T*V])
X={V:k/b,T:a*(b-k)/(m*k)}
verify('saddle',F.subs(X).applyfunc(sy.simplify)==sy.zeros(2,1) and sy.simplify(F.jacobian([T,V]).det().subs(X)+a*(b-k))==0,X)
verify('nullcline turning',sy.simplify((-b*F[1]).subs(V,k/b)-(k*m*T-a*(b-k)))==0,k*m*T-a*(b-k))
verify('monotone ratio',sy.expand((k-b*V)-(k-b*d)-b*(d-V))==0,b*(d-V))
verify('inward boundaries',F[1].subs(V,0)==a and F[1].subs(V,1)==-m*T,(a,-m*T))

payload = dict(problem_id='predicting-response-combination-evofos-3934mbe2023783', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "2ebff3531e8d48cb5262eac8492cb421ee1beb43b68ebc4ba2250a10841e6f21"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
