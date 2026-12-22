# PMC6156797 · Pharmacodynamic model (1)–(6), DICE and Tables 1–4
# https://pmc-oa-opendata.s3.amazonaws.com/PMC6156797.1/PMC6156797.1.xml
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

h=s.sqrt(2*s.log(4))
def g(x):return s.exp(-x*x/2)
# A common Gaussian normalization cancels in either comparison.
eq('midpoint',g(h),R(1,4))
eq('far endpoint',g(2*h),R(1,256))
test('reversed sum',g(0)+g(2*h)>2*g(h))
test('reversed likelihood',g(0)*g(2*h)<g(h)**2)
eq('deviance gain',2*s.log(g(h)**2/(g(0)*g(2*h))),2*s.log(16))
eq('regular parameter difference',3*3-3,6)
a,b,r,w,z=s.symbols('a b r w z',positive=True)
# At C0 times c^i, w=(EC50/C0)^H, r=c^(-H).
def Y(i):return a/(1+w*r**i)
def D(i):return 1/Y(i+1)-1/Y(i)
eq('ratio recovers r',s.cancel(D(1)/D(0)),r)
eq('amplitude inverse',s.cancel((1/Y(1)-r/Y(0))/(1-r)),1/a)
eq('recover EC50 power',a/Y(0)-1,w)
eq('two points insufficient model I first',3/(1+s.Integer(2)),1)
eq('model I second',3/(1+s.Integer(2)*R(1,4)),2)
eq('model II first',4/(1+s.Integer(3)),1)
eq('model II second',4/(1+s.Integer(3)*R(1,3)),2)
test('third point separates',3/(1+2*R(1,4)**2)!=4/(1+3*R(1,3)**2))
eq('zero maximum collapse',Y(2).subs(a,0))

payload=dict(problem_id='pharmacodynamic-genome-wide-associatio-01038tpj201483', tool='SymPy', verified=True,
             source_sha256='3b006820e11bab8eba5fb138bdd2d9578101b08a56ab591dd47789ff54661fb0',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
