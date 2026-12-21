# PMC10681545 · ksyn=BL·kdeg, Supplementary Information, Model Equations, tumor/skin/central IL6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10681545/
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

a,b,c,x,y,z,k,r,t,u,v,h=s.symbols('a b c x y z k r t u v h')
F=u-a*x
G=v-b*y
H=k*(r-z)+(t*a*x+c*b*y)
check('mass cancellation',t*F+c*G+H,t*u+c*v+k*(r-z))
check('determinant of two outputs',s.det(s.Matrix([[a,b],[-a*a,-b*b]])),a*b*(a-b))
check('hidden perturbation',a*(x+b*h)+b*(y-a*h),a*x+b*y)
check('equal exit rates',a*x+a*y,a*(x+y))

payload = dict(problem_id='mechanistically-modeling-peripheral-cy-01002psp412928', tool='SymPy', verified=True,
               source_sha256='ca0674f4a7ca39dbe3fb9019c58a5029126b2d9d28c1cfcfa317d25dba3ae194', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
