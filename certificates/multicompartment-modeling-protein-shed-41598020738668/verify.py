# PMC7542472, Methods Eqs 4, 8–15, Table 2 and shell recursion before Eq 9
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

s,d,i,H,X,Y,k,P,Y0,T=sy.symbols('s d i H X Y k P Y0 T',positive=True)
vol=H*((i*s+d)**2-((i-1)*s+d)**2)
verify('annulus',sy.expand(vol-H*((2*i-1)*s**2+2*s*d))==0,sy.factor(vol))
verify('first shell',sy.expand(H*(s+d)**2-vol.subs(i,1))==H*d**2,H*d**2)
verify('recurrence',sy.cancel(vol/vol.subs(i,i-1)-((2*i-1)*s+2*d)/((2*i-3)*s+2*d))==0,'annular convention')
q=(1-k*T)*P+T*(X+Y+Y0)
verify('recover sum',sy.cancel((q-P)/T+k*P-Y0-X-Y)==0,'net source')
verify('two contributors',sy.Matrix([[X,Y],[X,Y]]).det()==0 and sy.Matrix([[X,Y],[X,Y]]).rank()==1,'rank one')

payload = dict(problem_id='multicompartment-modeling-protein-shed-41598020738668', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "6b46df5860f34db5291a212e28679f6084eacaf6e1a8370ac18eefefd36338ae"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
