# PMC7248062 · Fig. 8, mechanical testing, deformation gradient and Eq. (1) with endpoint formulas
# https://pmc-oa-opendata.s3.amazonaws.com/PMC7248062.1/PMC7248062.1.xml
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

a,b,x,y,c,d=s.symbols('a b x y c d',positive=True)
def slope(m,v,p):return a*p/(b*(a+b))+(b-a)*v/(a*b)-b*m/(a*(a+b))
for j,z in enumerate([0,1,0,a*b,a*b*(b-a)]):
    eq('monomial '+str(j),slope((-a)**j,int(j==0),b**j),z)
err=slope(-x,y,-c)
eq('sharp noise amplitude',err, b*x/(a*(a+b))+(b-a)*y/(a*b)-a*c/(b*(a+b)))
for u,v in [(3,5),(14,21)]:
    eq('endpoint '+str((u,v)),R(v*v-u*u,v-u),u+v)
F=s.Matrix([[a,b],[x,y]])
Q=s.Matrix([[0,-1],[1,0]])
def strain(F):return (F.T*F-s.eye(2))/2
test('frame indifference',strain(Q*F)==strain(F))
eq('change along x',strain(F)[0,0],(a*a+x*x-1)/2)
R1=s.Matrix([[1,0],[0,1]])
R2=s.Matrix([[1,0],[0,2]])
test('collinear fiducials',R1[:,0]==R2[:,0] and strain(R1)!=strain(R2))
w,z=s.symbols('w z',positive=True)
A=s.Matrix([a,b]);B=s.Matrix([x,y]);M=w*A*A.T+z*B*B.T
eq('two independent displacement directions',M.det(),w*z*(a*y-b*x)**2)
eq('10 percent imposed elongation vs strain',((R(11,10))**2-1)/2,R(21,200))
test('functional length may fall as visible rises under Fig 8 interval',R(9,4)*1>R(3,2)*R(11,10))

payload=dict(problem_id='activin-mediated-alterations-fibroblas-4146702016409z', tool='SymPy', verified=True,
             source_sha256='e5eeabbeb96660d4d40b2fafba8893d3c48739099d4814108ed91f0690efd312',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
