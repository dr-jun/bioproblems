# PMC13093869 · Covariate and final model Eqs. 4–9, Model-Based Dosing Simulations · https://pmc.ncbi.nlm.nih.gov/articles/PMC13093869/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, expected=0):
    difference = s.factor(value - expected)
    if difference != 0:
        raise AssertionError((name, difference))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

c,q,x,y,h,z,a=s.symbols('c q x y h z a',positive=True)
M=s.Matrix([[-(c+q)/x,q/y],[q/x,-q/y]])
check('scaled rate matrix',s.simplify(M.subs({c:h**3*c,q:h**3*q,x:h**4*x,y:h**4*y})[0,0]-M[0,0]/h))
check('positive determinant',M.det(),c*q/(x*y))
check('real modes',M.trace()**2-4*M.det(),((c+q)/x-q/y)**2+4*q**2/(x*y))
H=a/(z+a)*((z*s.eye(2)-M).inv()[0,0])/x
check('integrated concentration',H.subs(z,0),1/c)
check('mean residence',-s.diff(H,z).subs(z,0)*c,1/a+(x+y)/c)

payload = dict(problem_id='tacrolimus-population-pharmacokinetic-4026202501529w', tool='SymPy', verified=True,
               source_sha256='43c46907d7cf5d9f1a8b15d171281ee1410275408ea60df876cab4c35df245f1', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
