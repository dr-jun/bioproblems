# PMC13648163 · Exposure-response equation, Figs. 2–5 and Table 2
# https://pmc-oa-opendata.s3.amazonaws.com/PMC13648163.1/PMC13648163.1.xml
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

a,b,t,x,y,z,h=s.symbols('a b t x y z h',positive=True)
eq('reference change',100*(a-b)/b,100*(a/b-1))
eq('ratio of means',((a*x+b*y)/(a+b)-1)*100,(a*100*(x-1)+b*100*(y-1))/(a+b))
eq('average versus cumulative', (a+b)/(2*t)-a/t,(b-a)/(2*t))
eq('endpoint-preserving change',s.integrate(h*(2*z-t),(z,0,t)))
eq('individual matching contrast',(x*a+y*b-x*b-y*a),(x-y)*(a-b))
for name,u,v in [('serum','1.4','1.8'),('SMG','1.1','1.9'),('heart','1.3','1.9'),('lungs','1','1'),('liver','1.1','1.7'),('kidney','.9','1.1')]:
    g,j=R(u),R(v)
    test(name+' feasibility as printed',bool(j>=max(g,1/g))==(name!='kidney'),(g,j))
    if name=='kidney':
        g=R('.91')
        test('kidney rounding restores feasibility',abs(g-R(u))<R('.05') and j>=max(g,1/g))
    high,low=g*j,g/j
    eq(name+' equal log weight AFE squared',high*low,g**2)
    eq(name+' equal log weight AAFE squared',high/low,j**2)
    test(name+' extrema sides',high>=1 and low<=1,(high,low))
test('SMG can exceed two fold',R('1.1')*R('1.9')>2)
nodes=[2,4,8]
f=s.prod(t-w for w in nodes)
for w in nodes:eq('same fitted value '+str(w),f.subs(t,w))
test('different later response',f.subs(t,10)!=0,f.subs(t,10))
eq('equal accumulation per period',s.integrate(a,(z,0,t))/t,a)

payload=dict(problem_id='translational-pbpk-modeling-exposure-101111cts70741', tool='SymPy', verified=True,
             source_sha256='eee8f2f36e7a2b02278a08558c2673f808c136380577a46091acf8b34c975dcc',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
