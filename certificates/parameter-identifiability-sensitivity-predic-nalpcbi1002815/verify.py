# PMC3527226 · Eqs. (1)–(3), Figs. 3–4 and 7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3527226/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,b,u,v,z=s.symbols('a b u v z',real=True,positive=True)
c=(u*a+v*b)/(u+v)
loss=u*(z-a)**2+v*(z-b)**2
check('profile completion',loss,(u+v)*(z-c)**2+u*v*(a-b)**2/(u+v))
check('stationary',loss.diff(z).subs(z,c))
check('strict threshold example',loss.subs({u:1,v:1,a:1,b:12,z:R(13,2)}),R(121,2))
check('feasible narrow ratio',R(11,2)*2,11)
check('product ambiguity',(u*z)*(v/z),u*v)
check('product sensitivity determinant',s.Matrix([u*v,2*u*v]).jacobian([u,v]).det())

payload = dict(problem_id='parameter-identifiability-sensitivity-predic-nalpcbi1002815', tool='SymPy', verified=True,
               source_sha256='8291e585c48a61e8c646f716c14a0ef8d30dc397f4a59b0325ad00127a13858b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
