# PMC13243196 · Eqs. (1)–(10), Tables 1–7, Supplement S1
# https://pmc-oa-opendata.s3.amazonaws.com/PMC13243196.1/PMC13243196.1.xml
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

a,b,x,z=s.symbols('a b x z',positive=True)
eq('comparison with linear base',a**2+b**2+x**2-(a+b)**2,x**2-2*a*b)
eq('single sinusoid full swing', (x-(-x))/2,x)
eq('RMS combination',sum(t**2 for t in [a,b,x]),s.Matrix([a,b,x]).dot(s.Matrix([a,b,x])))
for f in [1,R('1.2')]:
    for g in [R('1.1'),R('.9')]:
        test('motion coefficient '+str((f,g)),0<f*g/2<1,f*g/2)
# Complete partitions of the same N. Entries are counts in the upper tail.
for axis,counts in [('SI',[(4,3),(1,6),(1,8),(4,3),(2,9)]),
                    ('AP',[(2,3),(1,2),(2,2),(2,1),(2,2)]),
                    ('LR',[(2,3),(1,2),(2,2),(2,1),(2,7)])]:
    ts=list(map(sum,counts))
    test(axis+' mutually inconsistent totals',len(set(ts))>1,ts)
for n,m1,m2 in [(18,'5.5','7.1'),(21,'6.2','9.4'),(41,'5.2','14.6'),(8,'13.8','7.5'),(12,'8.2','9.0')]:
    u=(n*R(m1)+(61-n)*R(m2))/61
    test('SI means different beyond combined rounding '+m1,abs(u-R('7.5'))>R('.1'),u)
for k in (5,9):
    lower=R(61*k,61-k)*(10-R('3.65'))**2
    test('LR necessary SS lower bound '+str(k),lower>60*R('1.75')**2,lower)
for desc,base,proposed in [('PTV','460.2','410.0'),('V20','40.5','30'),('mean dose','18.3','17.2'),('NTCP','18','12')]:
    test('mean '+desc,R(proposed)<R(base),1-R(proposed)/R(base))
eq('D95 nominal change',R('96.9')-R('97.2'),-R('.3'))

payload=dict(problem_id='pca-based-respiratory-motion-01002acm270652', tool='SymPy', verified=True,
             source_sha256='e08f48599a4f3cdaaa0743d86258cf245fe0704a568d2e71fddaae9101bf691b',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
