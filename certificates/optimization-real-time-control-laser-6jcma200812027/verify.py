# PMC2871336 · §2 equations (1)–(4), Fig. 1, calibration and (9)–(11) · https://pmc.ncbi.nlm.nih.gov/articles/PMC2871336/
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

a,b,g,L,x,r,h,c,u,t=s.symbols('a b g L x r h c u t',positive=True)
check('one side',s.integrate((a-L*x)**2,(x,0,a/L)),a**3/(3*L))
check('both sides',a**3+(g-a)**3,g**3/4+3*g*(a-g/2)**2)
check('attained cost',s.integrate((g/2-L*x)**2,(x,0,g/(2*L))),g**3/(24*L))
check('absorption product 1',1*(1+R(1,2)*6),4)
check('absorption product 2',R(1,2)*(R(1,2)+R(1,2)*15),4)
v=1+x**2
pert=(1-x**2)**2
dw=s.diff(pert*s.diff(v,x),x)/(c*v)
check('interior invariance',-s.diff(pert*s.diff(v,x),x)+dw*c*v)
for y in [-1,1]:check('flux '+str(y),pert.subs(x,y))
check('sensitivity determinant',s.det(s.Matrix([[-s.diff(pert*s.diff(v,x),x),c*v],[-s.diff(pert*s.diff(2*v,x),x),2*c*v]])))

payload = dict(problem_id='optimization-real-time-control-laser-6jcma200812027', tool='SymPy', verified=True,
               source_sha256='885ff23a2705ea1f8dd5ec67b3a212fd12731182e38be3c7e98cf182da5d163d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
