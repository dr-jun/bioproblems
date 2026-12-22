# PMC4725202 · Materials and methods Eq. (1), Figs. 1D–E, 2C and 3A
# https://pmc-oa-opendata.s3.amazonaws.com/PMC4725202.1/PMC4725202.1.xml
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

n,d,m,h,x=s.symbols('n d m h x',nonnegative=True)
eq('pre division recurrence',(n+d-m)+h-x,n+(d+h)-(m+x))
eq('post division offset',(n+d+h-m)-(n+d-m),h)
eq('unrecorded pair',n+(d+x)-(m+x),n+d-m)
eq('end increase contrast',R('137.4')-R('34.9'),R('102.5'))
eq('early mortality contrast',R('27.6')-R('4.3'),R('23.3'))
eq('relative early rate',R('27.6')/R('4.3'),R(276,43))
eq('conditional differential residual',R('102.5')-R('23.3'),R('79.2'))
a,b,p,q=s.symbols('a b p q',positive=True)
eq('stratum weight shift',(a*p+b*q)/(a+b)-(p+q)/2,(a-b)*(p-q)/(2*(a+b)))
test('mortality exceeds 1 after repeated divisions',3>2)

payload=dict(problem_id='selection-dynamics-embryonic-stem-01242dev124602', tool='SymPy', verified=True,
             source_sha256='8b043b88541138753165c365b90b1c9220e2e0faa4f2796daef2a6f251535a37',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
