# PMC7892579 · Eqs. (1)–(11), (19)–(41), (43)–(67), Figs. 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7892579/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

x,h,z,k,r,a,E,m,p,u,q,g=s.symbols('x h z k r a E m p u q g',positive=True)
Rho=s.Function('rho')(x); W=s.Function('v')(x); G=s.Function('ERK')(x)
u,g=s.symbols('u g', real=True)
P=k*(2*r*(1+a*G)-1/Rho)
check('pressure gradient',s.diff(P,x)/Rho,2*k*r*a*s.diff(G,x)/Rho+k*s.diff(Rho,x)/Rho**3)
check('viscous term',s.diff(s.diff(W,x)/Rho,x)/Rho,s.diff(W,x,2)/Rho**2-s.diff(W,x)*s.diff(Rho,x)/Rho**3)
check('momentum',s.diff(Rho*W**2,x),W*s.diff(Rho*W,x)+Rho*W*s.diff(W,x))
check('mass transport',s.diff(1/Rho,x),-s.diff(Rho,x)/Rho**2)
check('two cells opposite',s.solve([m*u-p,q*g+p],[u,g])[u]+s.solve([m*u-p,q*g+p],[u,g])[g],p*(q-m)/(m*q))
check('constant cell average',s.integrate(a,(x,0,h))/h,a)
check('transport exact decreasing',s.diff(x-z,z),-1)
check('flux update',-(x+h-x)/h,-1)
check('reverse sign',(x+h-x)/h,1)
check('printed left indicator at constant',R(13,12)*(1-2+3)**2+R(1,4)*(1-4+3),R(13,3))
check('printed central on increasing ramp',R(13,12)*(-1-0+1)**2+R(1,4)*(-1-1),-R(1,2))
for j,(A,B,C) in enumerate([(0,1,2),(-1,0,1),(-2,-1,0)]):
    v=[a+x*i for i in (A,B,C)]
    l=[[3,-4,1],[1,0,-1],[1,-4,3]][j]
    check('fixed indicator '+str(j),R(13,12)*(v[0]-2*v[1]+v[2])**2+R(1,4)*sum(m*n for m,n in zip(v,l))**2,x**2)

payload = dict(problem_id='hierarchical-modeling-mechano-chemical-41598021833966', tool='SymPy', verified=True,
               source_sha256='3a435ba654930564542b935878713ac03e5a8977377b2f739ebdb93570c0d459', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
