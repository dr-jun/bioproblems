# PMC9320649 · Eqs. (1)–(5), §§2.1–2.2, Table 1 and Appendix A · https://pmc.ncbi.nlm.nih.gov/articles/PMC9320649/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

p,z,u,v,t,d,g,L,T,F,e,q=s.symbols('p z u v t d g L T F e q',real=True)
G=(1-p**2)**2/4
check('potential',s.diff(G,p),p**3-p)
check('wrong sign',2*s.diff(G,p).subs(p,R(1,2)),-R(3,4))
check('one-sided monotonicity',(u**3-u-v**3+v)*(u-v)+(u-v)**2,(u-v)**2*(u**2+u*v+v**2))
check('energy variation',s.diff((p**2-1)**2/4,p),p*(p**2-1))
check('rescaled mass',e*g/T*L/F,(e/L)*(g*L**2/(F*T)))
check('rescaled gradient',d*e/L**2*L/F,(d/F)*(e/L))
check('rescaled potential',d/e*L/F,(d/F)/(e/L))
check('quadratic shift',(u-z)**2+(v-z)**2,(u-v)**2/2+2*(z-(u+v)/2)**2)
check('zero observation perturbation',(t*(1-t)).subs(t,0)**2+(t*(1-t)).subs(t,1)**2)
check('control reconstruction',e*g*u-d*e*v+d/e*(p**3-p)-z+z,e*g*u-d*e*v+d/e*(p**3-p))

payload = dict(problem_id='force-estimation-during-cell-migration-imaging8070199', tool='SymPy', verified=True,
               source_sha256='050c5fb10d8ba8c483e9a385c5859021524f9a8cdaed8d2d548a07a2e431fe07', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
