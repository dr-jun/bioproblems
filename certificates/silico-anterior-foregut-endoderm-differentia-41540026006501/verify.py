# PMC12920931 · Eqs. 1–3, 6–9, 11–16, Model inference · https://pmc.ncbi.nlm.nih.gov/articles/PMC12920931/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,b,g,h,p,r,x,y,v,z,w=s.symbols('a b g h p r x y v z w')
da=(g-p)*a
db=h*b+p*a
T=a+b
check('total',da+db,g*a+h*b)
check('fraction',(db*T-b*(da+db))/T**2,(1-b/T)*(p+b/T*(h-g)))
check('interior inverse',((db*T-b*(da+db))/T**2)/(1-b/T)-b/T*(h-g),p)
check('boundary b=0',db.subs(b,0),p*a)
check('saturation',da.subs(a,0))
check('equal growth alias',(da+db).subs(h,g),T*g)
check('variance',2*v**2*(1+r),v**2+v**2+2*r*v*v)
rho=(R('145.8')/R('89.77'))**2/2-1
check('Table 2 percent',s.floor(100*rho+R(1,2)),32)
check('exchange null direction',((g+z)-(p+z))*a,da)
check('compensating growth',(h-z*a/b)*b+(p+z)*a,db)

payload = dict(problem_id='silico-anterior-foregut-endoderm-differentia-41540026006501', tool='SymPy', verified=True,
               source_sha256='bd2b605cb66fc92d71d09a2a95038437a950da66e2a0bd37f84ae7876cc69470', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
