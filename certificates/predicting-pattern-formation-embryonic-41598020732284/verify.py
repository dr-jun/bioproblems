# PMC7529768, Eqs. 1–4, Figs. 4 and 6, T+ and T− pattern distances
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

a,b,c,d,z=sy.symbols('a b c d z')
A=sy.Matrix([[1,1,0,0],[0,0,1,1]])
verify('two-zone information loss',A.rank()==2 and A*sy.Matrix([a,-a,b,-b])==sy.zeros(2,1),A.nullspace())
verify('normalized densities',A*sy.Matrix([1,0,0,1])==A*sy.Matrix([0,1,1,0]),(1,1))
verify('force bound',sy.expand((a+b)**2-(a*a+b*b+2*a*b*z)-2*a*b*(1-z))==0,'2ab(1-z)')
verify('affine threshold',sy.expand(((a*c+d)+(a*b+d))/2-a*(c+b)/2-d)==0,'invariant contour')

payload = dict(problem_id='predicting-pattern-formation-embryonic-41598020732284', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "89999489458dcd22cd5af13c30a78ec9a3dae4f7014a820a9fab5aa34b6cc279"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
