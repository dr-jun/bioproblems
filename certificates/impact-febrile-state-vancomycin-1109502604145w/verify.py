# PMC13593700 · Final CL equation, Tables I–IV, covariate selection and verification
# https://pmc-oa-opendata.s3.amazonaws.com/PMC13593700.1/PMC13593700.1.xml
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

p,z,w,d=s.symbols('p z w d',positive=True)
u,v=R('2.17'),R('3.4')
m=R('.423')
F=p**u/(R('49.1')**u+p**u)
G=p**v/(R('47.7')**v+p**v)
eq('maturation elasticity',p*s.diff(F,p)/F,u*(1-F))
eq('renal elasticity',p*s.diff(G,p)/G,v*(1-G))
eq('net early exponent',u-m*v,R('.7318'))
test('ordered factors above renal midpoint',R('49.1')>R('47.7') and u<v)
test('positive lower bound at half renal maturation',u/2>m*v/2)
for val in [1,10,30,40,48,49,50,80,160,800,1800]:
    a=(u*(1-F)-m*v*(1-G)).subs(p,val).evalf(25)
    test('age elasticity '+str(val),a>0,a)
eq('clearance ratio',z*R('1.27')/z,R(127,100))
eq('AUC ratio',d/(z*R('1.27'))/(d/z),R(100,127))
for i,x in enumerate(['1.19','1.27','1.35']):
    test('inverse bound '+str(i),R(100,135)<=1/R(x)<=R(100,119),1/R(x))
for i,(y,g) in enumerate([('863.55','-19.892'),('883.442','0'),('867.204','-16.238'),('882.455','-.987'),
 ('888.302','-15.962'),('859.488','-23.954'),('836.591','-46.851')]):
    delta=R(y)-R('883.442')
    test('OFV audit '+str(i),bool(delta==R(g))==(i!=4),(delta,R(g)))
eq('fever neutropenia literal',R('888.302')-R('883.442'),R('4.860'))
eq('implied if delta is right',R('883.442')-R('15.962'),R('867.480'))
eq('backward age adjusted',R('859.488')-R('836.591'),R('22.897'))
eq('backward flag',R('863.55')-R('836.591'),R('26.959'))

payload=dict(problem_id='impact-febrile-state-vancomycin-1109502604145w', tool='SymPy', verified=True,
             source_sha256='d1f6fd7f35e9b0ca0bbd31f820952b6db483f0d30f5a5b4d130e46d89e5fb7d2',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
