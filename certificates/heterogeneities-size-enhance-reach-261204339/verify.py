# arXiv:2612.04339 · 1D 3-Spring Model, Recruitment threshold to first-neighbor cells, Disorder, Figs. 2–4 · https://arxiv.org/abs/2612.04339
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

g,x,y,z,d,L,C,k,n,P,s0=s.symbols('g x y z d L C k n P s0',positive=True)
U=((x-2*y-x)**2+y**2+y**2+g*(x-2*y)**2)/2
check('minimum shift',s.diff(U,y).subs(y,g*x/(3+2*g)))
check('curvature',s.diff(U,y,2),6+4*g)
check('homogeneous',g/(3+2*g)-s0,(g*(1-2*s0)-3*s0)/(3+2*g))
check('support maximum',1+2*d-C*(1-d),1-C+(2+C)*d)
check('support minimum',1-2*d-C*(1+d),1-C-(2+C)*d)
check('triangle difference',s.integrate(d-(C-1-(1+C)*z),(z,L,x)),(d+1-C)*(x-L)+(1+C)*(x**2-L**2)/2)
check('full triangle',s.integrate(d-z,(z,-d,d)),2*d**2)
check('mean field',s.diff(((x-1)**2+g*P**2*x+(1-x)**2/n)/2,x).subs(x,1-g*P**2*n/(2*(n+1))))
check('threshold',g*P**2/(2*(n+1))-s0,(g*P**2-2*(n+1)*s0)/(2*(n+1)))

payload = dict(problem_id='heterogeneities-size-enhance-reach-261204339', tool='SymPy', verified=True,
               source_sha256='255fe59305bb69d82aec589a82e17968f1a2a1805b614cfebde347cb73abcba1', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
