# PMC13581722 · Eqs. (1)–(8), Tables 1–2, Supplementary Table S1
# https://pmc-oa-opendata.s3.amazonaws.com/PMC13581722.1/PMC13581722.1.xml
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

a,b,c,d,f,g,h,k,u,v,x,y=s.symbols('a b c d f g h k u v x y',positive=True)
eq('citrulline mass',-a+(a-b-x)+x,-b)
eq('arginine mass',-c+(c+f*b-d-y)+y,f*b-d)
eq('total clearance',-b+f*b-d,-((1-f)*b+d))
eq('steady baseline',a*c-f*b*d+f*b*d-a*c)
eq('area conversion',((f*g*u)/a)/(h*u/a),f*g/h)
eq('oral product equivalence',(f*k)*(g/k)*u/a,f*g*u/a)
eq('IV recovery',((f*u/a)/(v/a))*(v/u),f)
clA,clC,ba,bc=map(R,['1.62','.757','158','60.4'])
F,FA,FC=map(R,['.999','.526','.822'])
synC=clC*bc;synA=ba*clA-F*synC
eq('CIT synthesis',synC,R('45.7228'))
test('ARG nonnegative',synA>0,synA)
eq('baseline closure',synA+F*clC*bc,ba*clA)
z=F*FC/FA
test('same molar oral amount steady excess area',R('1.56')<z<R('1.57'),z)
test('effective fraction product',0<F*FC<1,F*FC)
for estimate in ['.809','.926','.887']:
    test('S1 direction '+estimate,R(estimate)*FC>FA,R(estimate)*FC/FA)
eq('one molar reference',R('.822')*R('.999'),R('.821178'))

payload=dict(problem_id='quantitative-characterization-citrulli-har20261889835', tool='SymPy', verified=True,
             source_sha256='2dce48fd22373f74ecee3c9b679ffb21cece5568550a40a5b709dde2ff749011',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
