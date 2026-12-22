# PMC11336155 · Macro-scale and mechanical data analysis, Micro-scale data analysis, Fig. 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11336155/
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

x,y,z,g,h,a,b,c=s.symbols('x y z g h a b c',positive=True)
F=s.Matrix([[x,g,0],[0,y,h],[0,0,z]])
C=F.T*F
check('volume',C.det(),F.det()**2)
check('planar missing shear',C[:2,:2].det(),C[0,0]*C[1,1]-C[0,1]**2)
check('stretch',(1+2*(x*x-1)/2),x*x)
check('equal transverse incompressibility',(x*x-1)/(x*(x+1)),1-1/x)
check('ratio from Green strain',(1-1/x)/(x*x-1),1/(x*(x+1)))
check('small strain boundary',s.limit(1/(x*(x+1)),x,1),R(1,2))
check('secant',(a*c+b*c*c-a*x-b*x*x)/(c-x),a+b*(x+c))
check('affine fiber',(F*s.Matrix([a,b,c])).dot(F*s.Matrix([a,b,c])),(s.Matrix([a,b,c]).T*C*s.Matrix([a,b,c]))[0])

payload = dict(problem_id='quantification-age-related-changes-11357024011999', tool='SymPy', verified=True,
               source_sha256='fb32c86d9e4ac8d7351b1ba5056d73646adede2f14b01ec1adde1c0c6ae089c0', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
