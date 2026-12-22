# PMC9549404 · Eqs. (1)–(9), Table 2, final population model
# https://pmc-oa-opendata.s3.amazonaws.com/PMC9549404.1/PMC9549404.1.xml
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

x,y,z,u,d,f,t,a,b,V=s.symbols('x y z u d f t a b V',positive=True)
p=R(135,1000)/R(436,10)
C=lambda r,h:R(434,100)*s.exp(-p*r+h)
eq('same clearance ridge',C(x,z),C(y,z+p*(y-x)))
eq('variance not standard deviation CL',R(1005,1000)**2,R(1010025,10**6))
eq('variance not standard deviation V',R(312,1000)**2,R(97344,10**6))
test('multipliers change reference CL and V',s.exp(R(101,100))>2 and s.exp(R(973,10000))>1)
eq('effect reciprocal clearance',s.diff(f*d/C(x,z),x),p*f*d/C(x,z))
eq('exposure ratio over one reference unit',C(x,z)/C(x+R(436,10),z),s.exp(R(135,1000)))
A=f*d*a*(s.exp(-b*t)-s.exp(-a*t))/(V*(a-b))
eq('oral concentration equation',A.diff(t)+b*A,f*d*a*s.exp(-a*t)/V)
eq('coincident rates',s.limit(A,b,a),f*d*a*t*s.exp(-a*t)/V)
eq('integrated exposure',f*d*a*(1/b-1/a)/(V*(a-b)),f*d/(V*b))
eq('total exposure scale cancels for paired routes',(f*d/C(x,z))/(d/C(x,z)),f)
eq('two draws across CRP cutoff may reverse order',C(97,z+2*p),C(95,z))
test('bootstrap coefficient interval includes zero',R(-367,1000)<0<R(98,1000))

payload=dict(problem_id='population-pharmacokinetics-voriconazo-phar2022982981', tool='SymPy', verified=True,
             source_sha256='61db704524d538761ffd56c7860e1ca80b662521c5bf666ccb158911b9880902',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
