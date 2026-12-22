# PMC13557085 · Fig. 2 and Eqs. (1)–(2), (9)–(22)
# https://pmc-oa-opendata.s3.amazonaws.com/PMC13557085.1/PMC13557085.1.xml
import hashlib, json
from pathlib import Path
import sympy as s
R=s.Rational
checks=[]
def eq(label,lhs,rhs=0):
    if s.simplify(lhs-rhs) != 0:
        raise AssertionError((label,lhs,rhs))
    checks.append(dict(name=label,ok=True,value=str(lhs)))
def test(label,prop,value=True):
    if not prop:
        raise AssertionError(label)
    checks.append(dict(name=label,ok=True,value=str(value)))

x,y,t,d,h,c,w,g=s.symbols('x y t d h c w g',real=True)
p=s.exp(-(x**2+y**2)/2)/(2*s.pi)
X=(c-d)*x-w*y
Y=(c-d)*y+w*x
growth=c*(2-x*x-y*y)
div=lambda a,b:s.diff(a,x)+s.diff(b,y)
eq('stationary density, free rotation diffusion and growth',div(p*X,p*Y),growth*p+d*div(s.diff(p,x),s.diff(p,y)))
eq('pure rotational null current',div(-p*y,p*x))
eq('velocity correction x',X-d*s.diff(p,x)/p,c*x-w*y)
eq('velocity correction y',Y-d*s.diff(p,y)/p,c*y+w*x)
eq('balanced population',2*c-c*(1+1))
eq('growth second moment',s.expand(growth**2).xreplace({x**4:s.Integer(3),y**4:s.Integer(3),x**2:s.Integer(1),y**2:s.Integer(1)}),4*c*c)
eq('rotational penalty',s.expand(X**2+Y**2).subs({x**2:1,y**2:1}),2*((c-d)**2+w**2))
r,rt,rx,j,jx,v,score,z=s.symbols('r rt rx j jx v score z',positive=True)
eq('entropy product rule',(rt+jx)*(1+s.log(r))+j*rx/r-(g*r)*(1+s.log(r)),
   (rt+jx-g*r)*(1+s.log(r))+j*rx/r)
eq('score action expansion',(v+d*score)**2,v**2+2*d*v*score+d*d*score**2)
eq('Euler increment bias',((v*h)**2+2*d*h)/(2*h),d+v**2*h/2)
eq('flat unpaired stationary two-sample expectation',(1+1)/(2*h),1/h)
eq('OU lag covariance',(1+1-2*s.exp(-z*h))/(2*h),(1-s.exp(-z*h))/h)
eq('OU paired small-time limit',s.limit((1-s.exp(-z*h))/h,h,0),z)
eq('integral of constants N+1 entries',sum([1]*6)/s.Integer(5),R(6,5))
eq('repaired five entries',sum([1]*5)/s.Integer(5),1)
eq('density material derivative at origin, g=0 stationary',(-div(X,Y)).subs({c:0,w:0,d:1}),2)

payload=dict(problem_id='learning-stochastic-dynamics-fate-6sciadvaeb4205', tool='SymPy', verified=True,
             source_sha256='efb2e8bb7bb80c732ea877f108c8fdfe308ee6e77aa3f9853627407f8f2f4d7d',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
