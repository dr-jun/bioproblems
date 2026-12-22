# PMC3377928 · Eqs. (1)–(3), Figs. 4–7, Results · https://pmc.ncbi.nlm.nih.gov/articles/PMC3377928/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

w,F,H,G,q,r,U,V,M,L=s.symbols('w F H G q r U V M L',positive=True)
check('flow weighting',(q*F+r*G)/(q+r)-(F+G)/2,(q-r)*(F-G)/(2*(q+r)))
check('reversal',R(3,10)*2-R(1,2),R(1,10))
check('equal flow',((q*F+r*G)/(q+r)).subs(r,q),(F+G)/2)
check('stress exceedance',80-R('37.9'),R('42.1'))
check('exposure area',s.integrate(80*(1-w/U),(w,0,U)),40*U)
n=R('0.3568')
vis=R('.00345')+(R('.056')-R('.00345'))*(1+(R('3.313')*w)**2)**((n-1)/2)
check('viscosity at rest',vis.subs(w,0),R('.056'))
check('viscosity limit',s.limit(vis,w,s.oo),R('.00345'))
check('stress derivative',s.diff(w*vis,w),R('.00345')+(R('.056')-R('.00345'))*(1+n*(R('3.313')*w)**2)*(1+(R('3.313')*w)**2)**((n-3)/2))
check('Stokes ratio',(U*w*w/(18*M))/(L/V),U*w*w*V/(18*M*L))

payload = dict(problem_id='simulation-haemodynamic-flow-head-neck-61475925x10104', tool='SymPy', verified=True,
               source_sha256='0d3e4e9c3e74f904ee1683fce0ed02a35c912fc04b5f92d4ed0eb8b10f2f704c', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
