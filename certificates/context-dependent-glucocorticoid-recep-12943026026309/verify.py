# PMC13195835 · Methods, H-score, migration speed, wound closure and nuclear GR ratio · https://pmc.ncbi.nlm.nih.gov/articles/PMC13195835/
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

x,y,u,v,h,z,a,b=s.symbols('x y u v h z a b')
check('translated length',(x+u-u)**2+(y+v-v)**2,x*x+y*y)
check('horizontal printed',(3*0)**2)
check('orthogonal length',(3**2+4**2)**s.S.Half,5)
check('literal product',s.sqrt(3**2*4**2),12)
check('correct ratio',(z*h/a)/((z*v-z*h)/(b-a)),h*(b-a)/(a*(v-h)))
check('unit counterexample',R(6,2)/R(14-2,6-2),1)
check('intensity ratio',R(6,2)/R(14-6,6-2),R(3,2))
check('closure',100*(a-b)/a,100-100*b/a)

payload = dict(problem_id='context-dependent-glucocorticoid-recep-12943026026309', tool='SymPy', verified=True,
               source_sha256='fe035d763a49a048804a09f43ac4d2be2daa4377d096a378854fbb73ebba49c9', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
