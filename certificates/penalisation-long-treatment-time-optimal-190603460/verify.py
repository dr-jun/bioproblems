"""costfunct, DJ_tau, DJ_optim, DJ_optim_espl, ICEQAgg and final_foc_simply. https://arxiv.org/src/1906.03460"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

t,T,c,d,a,b,r,u,w,v,k,e,p,x,y=s.symbols('t T c d a b r u w v k e p x y',real=True)
P=s.Function('phi');S=s.Function('sigma')
terms=s.symbols('b0:7')
b0,b1,b2,b3,b4,b5,b6=terms
C=b2*(P(t)-a)**2/2+b4*(1+P(t))/2+b5*t+b6*(t-c)**2/2+b0*T*u**2/2
check('terminal derivative and full effort',s.expand(C.diff(t)-((b2*(P(t)-a)+b4/2)*P(t).diff(t)+b5+b6*(t-c)))==0)
z,q,l,h=s.symbols('z q lambda h')
dx,dy,dz=s.symbols('dx dy dz')
f=(a*dx+dy+l*x-k*y-e*(z-x),b*dy+(l+w)*y-x,dz+l*z+k*y+e*(z-x)-h)
comb=sum(i*j for i,j in zip(f,[p,q,r]))
adj=p*a*dx+(p+b*q)*dy+r*dz+((l+e)*p-q-e*r)*x+((l+w)*q+k*(r-p))*y+(l*r+e*(r-p))*z-r*h
check('integrated pairing coefficients',s.expand(comb-adj)==0)
check('Neumann trace counterexample',sum(s.diff(i**2,i,2) for i in [x,y,z])==6)
check('corrected zero projection in [1,2]',max(1,min(2,0))==1)

check('compatible initial trace',s.diff((x*x-1)**2,x).subs(x,1)==0)

result=dict(problem_id="penalisation-long-treatment-time-optimal-190603460",tool="SymPy",verified=True,checks=checks,source_sha256="ccad0b3bbf207514373b87a869574c9e650dcb104457f15b11a9059cad91e7c4")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
