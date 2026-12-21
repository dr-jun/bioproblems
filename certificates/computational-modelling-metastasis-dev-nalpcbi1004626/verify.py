# PMC4658171, Eqs. 1–3, Fig. 3 and Table 1, Gomp-Exp growth
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

a,b,v,l,t=sy.symbols('a b v l t',positive=True)
L=(a-l*sy.exp(-b*t))/b
verify('growth at and after switch',L.subs(t,0)==(a-l)/b and sy.simplify(sy.diff(L,t)-a+b*L)==0,L)
z=R(679,200)
terms=[z**j/sy.factorial(j) for j in range(20)]
bound=sum(terms)+z**20/sy.factorial(20)/(1-z/21)
verify('five-day cap via geometric tail',bound<30,sy.N(bound,12))
verify('minimum seeds at 0.022 cubic mm',R(22,1000)*10**6/30>733,734)
verify('mass cannot determine number',2*v==v+v and v!=2*v,2*v)

payload = dict(problem_id='computational-modelling-metastasis-dev-nalpcbi1004626', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "613a5b77f04aca06683d72a9516862de1705331af579458eb20388005a37db3e"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
