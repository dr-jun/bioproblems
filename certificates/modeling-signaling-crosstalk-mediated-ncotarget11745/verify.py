# PMC5325420 · Eqs. (1)–(5), Fig. 6B–C, Materials and Methods · https://pmc.ncbi.nlm.nih.gov/articles/PMC5325420/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

x,y,z,t,a,b,c,r,K,V,d,g=s.symbols('x y z t a b c r K V d g',positive=True)
B=lambda x,y,z:z-x-y+x*y
check('correct inhibition',B(1-x,1-y,1-z),x*y-z)
check('printed orientation',B(x-1,y-1,z-1),z+x*y-2*(x+y)+2)
check('independent printed bias',B(x-1,y-1,x*y-1),2*(1-x)*(1-y))
check('printed bias example',B(-R(1,2),-R(1,2),-R(3,4)),R(1,2))
check('true independence',B(R(1,2),R(1,2),R(3,4)))
check('increased inhibition',B(R(1,2),R(1,2),R(9,10)),R(3,20))
check('RDE',(a-b)/a-(c-r)/c,(a*r-b*c)/(a*c))
h=V*(1-x)*y/(g*K+1-x)
check('target term derivative',s.diff(h,g),-K*V*(1-x)*y/(g*K+1-x)**2)
check('suppression boundary',(h.subs({V:-1,x:0,y:1,g:1,K:R(4,5)})),-R(5,9))
check('lower endpoint',R(2,5)/(1+R(4,5))-R(5,9),-R(1,3))

payload = dict(problem_id='modeling-signaling-crosstalk-mediated-ncotarget11745', tool='SymPy', verified=True,
               source_sha256='a54c921af0144a0d98f8821b4acc6005801ec2704f163d2a10086cddb5599e06', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
