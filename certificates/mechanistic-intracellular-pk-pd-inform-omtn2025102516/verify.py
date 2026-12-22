# PMC12002994 · Eqs. (1), (5)–(16), Figs. 1–4
# https://pmc-oa-opendata.s3.amazonaws.com/PMC12002994.1/PMC12002994.1.xml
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

a,c,T,m,u,v,j,k,f,h,g,d,L,Q,R0=s.symbols('a c T m u v j k f h g d L Q R0',positive=True)
du=j-(a+c)*u
dv=k-(a+c)*v
dm=a*T-a*m-j-k
y=m+u+v
dy=dm+du+dv
eq('both binding terms cancel',dy,a*T-a*y-c*(u+v))
low=a*T/(a+c)
eq('integrating factor residual',s.expand((a+c)*(y-low)+dy),c*m)
eq('no cleavage',low.subs(c,0),T)
eq('turnover sensitivity',s.diff(low,a),T*c/(a+c)**2)
eq('cleavage sensitivity',s.diff(low,c),-T*a/(a+c)**2)
# At a stationary point let x be sum of free binary complexes, f=Kon/V
x=s.symbols('x',positive=True)
M=a*T/(a+f*x)
U=f*x*M/(a+c)
eq('stationary total fraction',(M+U)/T,a/(a+c)+a*c/((a+c)*(a+f*x)))
eq('finite occupation sensitivity',s.diff((M+U)/T,x),-a*c*f/((a+c)*(a+f*x)**2))
eq('asymptote for unbounded association',s.limit((M+U)/T,x,s.oo),a/(a+c))
eq('washout gap',((M+U)/T).subs(x,0),1)
# SR is binary if free RISC=R0-SR-SRM. In the printed equations
# the association propensity at SR=0 and SRM>0 has the wrong sign.
eq('printed association at SR=0, SRM=1, f=m=1',(f*(x-u)*m).subs({f:1,x:0,u:1,m:1}),-1)
eq('repaired association for binary amount',f*((x+u)-u)*m,f*x*m)
ds=h*(R0-x-u)-(g+d)*x-f*x*m+(a+c-g)*u
eq('corrected capacity balance',ds+f*x*m-(a+c)*u,h*(R0-x-u)-(g+d)*x-g*u)
eq('stationary capacity relation',s.solve(h*(R0-x-u)-(g+d)*x-g*u,x)[0],(h*R0-(g+h)*u)/(h+g+d))

payload=dict(problem_id='mechanistic-intracellular-pk-pd-inform-omtn2025102516', tool='SymPy', verified=True,
             source_sha256='9e0da52f2241220c6c32444de31d6430a756b04d1cb4f8ae7dcec77f2333c6ec',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
