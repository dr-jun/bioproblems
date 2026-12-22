# PMC7724925 · Pharmacokinetic Analysis, Tables 1–2 and trial endpoints
# https://pmc-oa-opendata.s3.amazonaws.com/PMC7724925.1/PMC7724925.1.xml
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

A,B,a,b,t=s.symbols('A B a b t',positive=True)
C=A*s.exp(-a*t)+B*s.exp(-b*t)
eq('IV origin',C.subs(t,0),A+B)
eq('integrated exposure',s.integrate(C,(t,0,s.oo)),A/a+B/b)
eq('first moment',s.integrate(C*t,(t,0,s.oo)),A/a**2+B/b**2)
eq('MRT excess over fast residence',(A/a**2+B/b**2)-(A/a+B/b)/a,B*(a-b)/(a*b**2))
eq('MRT deficit to slow residence',(A/a+B/b)/b-(A/a**2+B/b**2),A*(a-b)/(b*a**2))
def col(txt):return list(map(R,txt.split()))
iv=col('25.09 24.61 28.40 35.45 14.91 33.96')
td=col('12.37 7.68 14.70 28.42 7.29 15.73')
rows=zip([61,63,66,67,68,70],col('34.01 25.12 36.02 41.52 37.80 33.52'),
         col('1.13 2.17 1.99 2.32 1.28 3.11'),col('2.11 2.03 2.41 2.54 3.60 2.58'),
         col('0.15 0.20 0.17 0.15 0.37 0.16'),col('43.33 33.17 37.54 122.86 35.25 32.31'),
         iv,col('87.68 89.41 77.47 62.06 147.53 64.79'))
for i,u,v,j,k,o,area,clearance in rows:
    test(str(i)+' origin difference beyond display rounding',abs(u+v-o)>R(15,1000),o-u-v)
    auc=u/j+v/k
    mrt=(u/j**2+v/k**2)/auc
    test(str(i)+' biexponential residence',1/j<mrt<1/k,(auc,mrt))
    test(str(i)+' NCA product within display bounds',
         (area-R(1,200))*(clearance-R(1,200))<=2200<=(area+R(1,200))*(clearance+R(1,200)),
         area*clearance)
test('IV six mean',abs(sum(iv)/6-R('27.07'))<=R('.005'),sum(iv)/6)
test('transdermal six mean',abs(sum(td)/6-R('14.36'))<=R('.005'),sum(td)/6)
ratio=2*sum(td)/(3*sum(iv))
test('independent groups dose-normalized point ratio',R('.353')<ratio<R('.355'),ratio)
eq('sensitivity to common proportional clearance change',ratio*R(3,2),sum(td)/sum(iv))

payload=dict(problem_id='evaluation-pharmacokinetics-efficacy-t-1093tastxaa198', tool='SymPy', verified=True,
             source_sha256='9072e4b1e365ff919195577e236160e034e9f6481fa92e40138ee65d6871c5de',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
