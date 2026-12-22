# PMC8730472 · Eqs. (1)–(20), Tables 1–2, Figs. 9–10
# https://pmc-oa-opendata.s3.amazonaws.com/PMC8730472.1/PMC8730472.1.xml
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

x,u,v,k,t=s.symbols('x u v k t',positive=True)
B=[x,536*x/R('332.3'),166*536*x/(R('332.3')*R('166.3'))]
eq('gut removal',R('166.3')+536,R('702.3'))
eq('blood input',536*x,R('332.3')*B[1])
eq('marrow input',166*B[1],R('166.3')*B[2])
q=0;ins=[]
for i,b in enumerate(B):
    d=R('.119')*R('.172')+R('.023')*b
    n=(R('.0405')+R('.023')*b)/(R('.02')+d)
    eq('naive balance '+str(i),n*(R('.02')+d),R('.0405')+R('.023')*b)
    j=s.cancel(d*n)
    ins.append(j)
    q=s.cancel((j+R('.173')*q)/(R('.237') if i<2 else R('.064')))
    test('positive lower domain '+str(i),d.subs(x,R('-.11'))>0)
    test('steady response increasing '+str(i),all(z>0 for z in s.Poly(s.fraction(s.cancel(s.diff(j,x)))[0],x).all_coeffs()))
test('rounded baseline discrepancy',R('.724')<q.subs(x,0)<R('.725'),q.subs(x,0))
pole=R('.72')*(1+R('.489'))
for z in ['-.11','0','.18','.20','.29141','.29142']:
    y=q.subs(x,R(z))
    test('below singular level '+z,bool(y<pole)==(R(z)<=R('.29141')),y.evalf(15))
z=s.cancel(q/R('.72')-1)
A=1+3*z/(R('.489')-z)
W=1+R('.82')*(A-1)
for dose in ['-.11','.18','.20']:
    y,z=[val.subs(x,R(dose)) for val in [A,W]]
    test('finite positive steady signals '+dose,y>0 and z>0,(y.evalf(15),z.evalf(15)))
eq('monotonicity identity',(u*t/(v-t)-u*x/(v-x))*(v-t)*(v-x),u*v*(t-x))
eq('bounded alternative at positive pole', (u*t/(v+t)).subs(t,v),u/2)
eq('initial Treg residual',R('.119')*R('.172')-R('.237')*R('.086'),R('.000086'))

payload=dict(problem_id='mathematical-modeling-gut-bone-acsiecr1c02949', tool='SymPy', verified=True,
             source_sha256='8760034fa08304f4040b9a26803dd1db23a6d197260b058504d2cdfc6f1fccda',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
