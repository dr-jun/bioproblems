# PMC9494998 · §4.6 Eqs 2–6, Tables 4–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9494998/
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

def asint(x):
    return int(bool(x))

x=s.Matrix([-1,0,1])
y=s.Matrix([1,-2,1])
check('centered residual',sum(y))
check('OLS orthogonality',x.dot(y))
check('Eq4 literal numerator',sum(y)*y.dot(y))
check('residual variance',y.dot(y),6)
check('slope variance',y.dot(y)/x.dot(x),3)
check('Eq5 squared after repairing Eq4 only',y.dot(y)/x.dot(x)**2,R('1.5'))
for tag,b,lo,hi,l,h in [('IM peak','1.303','.81','1.80','.84','1.16'),('IM area','1.2833','.69','1.68','.74','1.26'),('SC peak','.6031','.11','1.10','.84','1.16'),('SC area','7.46','.05','1.04','.74','1.26')]:
    b,lo,hi,l,h=map(R,[b,lo,hi,l,h])
    check(tag+' interval inside',asint(l<=lo and hi<=h),0)
    check(tag+' null slope unity still inside',asint(lo<=1<=hi),1)
    check(tag+' can be centered within 0.006',asint(abs((lo+hi)/2-b)<=R('.006')),asint(tag in ['IM peak','SC peak']))
for i,(a,d,f) in enumerate(zip(['3.99','7.53','24.89','3.47','6.61','9.33'],['2.5','5','10']*2,[89,84,139,77,74,52])):
    val=500*R(a)/(R('8.91')*R(d))
    check('last-area normalized within one percentage point '+str(i),asint(abs(val-f)<1),1)
check('SC minimum peak time',min(map(R,['2.20','2.00','3.00'])),2)

payload = dict(problem_id='plasma-protein-binding-rate-iotics11091241', tool='SymPy', verified=True,
               source_sha256='9dce7dea3091c40561adef9eb05e7633bf3c17328b3c405297b8f7da9a6a8f9d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
