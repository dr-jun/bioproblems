# PMC2859749 · Figure 2B, Additional File 2 SBML, R01–R18 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2859749/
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

x,L=s.symbols('x L',positive=True)
Y=2*R('.0425')*R('.0006')/(R('.000193')*R('.0000965'))
X=2*R('.012')*R('.0006')/R('.000193')**2
off=R('.042')+R('39.3')*x/(1000+x)
y=s.cancel(Y*R('.01')/(R('.01')+off))
A=R('6.499999999999999e-5')+R('2.01')*L/(10000+L)/(1+y/R('1.11'))
B=R('.08')*y/(150+y)
T=s.cancel(X*A/(A+B));F=s.cancel(T-x)
D=s.cancel((1+y/R('1.11'))*(B*x/(X-x)-R('6.499999999999999e-5')))
lig=s.cancel(10000*D/(R('2.01')-D))
def nroot(expr,l,r):
 n,d=s.cancel(expr).as_numer_denom()
 assert s.Poly(d,x).count_roots(l,r)==0
 return s.Poly(n,x).count_roots(l,r)
check('degree',s.degree(F.as_numer_denom()[0],x),3)
check('positive activation boundary',nroot(D,0,X-R(1,10000)),1)
check('upper activation boundary',nroot(D-R('2.01'),0,X-R(1,10000)),1)
for func in [D,D-R('2.01'),D.diff(x)]:
 assert s.Poly(s.cancel(func).as_numer_denom()[0],x).count_roots(X-R(1,10000),X)==0
check('turning points',nroot(D.diff(x),0,X-R(1,10000)),2)
for z,lo,hi in [('3.94481796724','196.90293','196.90294'),('135.49800264966','47.61019','47.61020')]:
 l=R(z)-R('0.00000000001');r=R(z)+R('0.00000000001')
 check('unique turning point near '+z,nroot(D.diff(x),l,r),1)
 check('simple turning point near '+z,nroot(D.diff(x,2),l,r),0)
 for target in [lo,hi]:
  assert nroot(lig-R(target),l,r)==0
 assert R(lo)<lig.subs(x,l)<R(hi)
check('inverse stimulus',s.cancel(F.subs(L,lig)))
check('decreasing other markers',s.sign(y.diff(x).subs(x,1)),-1)
check('strict repression',nroot(y.diff(x),0,X))
for val,n in [(0,1),(47,1),(48,3),(100,3),(196,3),(197,1),(200,1),(10000,1)]:
 check('fixed points at '+str(val),nroot(F.subs(L,val),0,X),n)
for l,r,yl,yr,sg in [('1','1.001',299,301,-1),('24.90','24.91',27,28,1),('299.96','299.98',3,4,-1)]:
 l,r=R(l),R(r)
 check('basal root '+str(l),nroot(F.subs(L,100),l,r),1)
 assert yl<y.subs(x,r)<y.subs(x,l)<yr
 df=F.subs(L,100).diff(x)
 check('transversality '+str(l),nroot(df,l,r),0)
 check('feedback minus unity '+str(l),s.sign(df.subs(x,l)),sg)
check('inverse endpoints',s.sign(D.subs(x,0)),-1)
check('stimulus increases activation',s.diff(R('2.01')*L/(10000+L),L),20100/(10000+L)**2)

payload = dict(problem_id='stochastic-lymphocyte-terminal-differentiati-18617520509440', tool='SymPy', verified=True,
               source_sha256='b5403295d6a1a044956ddfc749555bbd57745db64abb6ddbce98670f6b2c46f6', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
