# PMC3771985 · Eqs. (1)–(3), (9), Figs. 4–5 and sensitivity analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC3771985/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

m,x,y,n,k,d,f,p,r=s.symbols('m x y n k d f p r',positive=True)
check('boundary identity',(x/(x+y)+n/(n+k))/2,1-(y/(x+y)+k/(n+k))/2)
check('gap under exposure',1-(m-1+1-1/d)/m,1/(m*d))
check('equal degree threshold',1-k/(m*d)-r,(m*d*(1-r)-k)/(m*d))
check('mean versus pooled',(x/(x+y)+n/(n+k))/2-(x+n)/(x+y+n+k),(x*k-n*y)*(n+k-x-y)/(2*(x+y)*(n+k)*(x+y+n+k)))
check('chain example',(R(1,2)+1)/2,R(3,4))
check('pooled example',R(2,3)-R(3,4),-R(1,12))
check('relative sensitivity',((f+p*r)/f-1)/(p/d),r*d/f)
check('quadratic finite difference',((d+p)**2/d**2-1)/(p/d),2+p/d)

payload = dict(problem_id='organisation-colonic-crypt-theoretical-nalpone0073204', tool='SymPy', verified=True,
               source_sha256='aff204fdc736d2723de7e922e2b974b364e402840c811d13bbca03d3d135689a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
