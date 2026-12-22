# PMC4568448 · Eqs. (1)–(2) in fluorescence and PIV methods, Figs. 3B–D and 8
# https://pmc-oa-opendata.s3.amazonaws.com/PMC4568448.1/PMC4568448.1.xml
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

x,y,a,b,c,d,r,m=s.symbols('x y a b c d r m',real=True)
v=s.Matrix([a*x+b*y,c*x+d*y])
J=v.jacobian([x,y])
eq('symmetric shear',(m*(J+J.T))[0,1],m*(b+c))
eq('printed vs constitutive',m*m*(b*b+c*c)-m*m*(b+c)**2,-2*m*m*b*c)
eq('dissipation contribution',2*m*((b+c)/2)**2*2,m*(b+c)**2)
eq('upper squared bound slack',2*(b**2+c**2)-(b+c)**2,(b-c)**2)
for idx,(u,w) in enumerate([(1,-1),(1,1),(1,0)]):
    eq('physical shear square '+str(idx),(u+w)**2,[0,4,1][idx])
    eq('proxy square '+str(idx),u*u+w*w,[2,2,1][idx])
eq('rigid rotation determinant',s.det(s.Matrix([[0,-r],[r,0]])),r**2)
eq('intensity calibration',((1-r)*a+r*b-a)/(b-a),r)
eq('affine calibration invariance',((m*c+d)-(m*a+d))/((m*b+d)-(m*a+d)),(c-a)/(b-a))
eq('3 min aggregate increment',R('55.2')-R('31.3'),R(239,10))
eq('42 degree ratio',R('55.2')/R('31.3'),R(552,313))
eq('conditional independent release of retained fraction',R('23.9')/(100-R('31.3')),R(239,687))
eq('reported peak in pascals',R('0.26')*R(1,10),R('0.026'))

payload=dict(problem_id='disposable-microfluidic-device-control-07150thno12295', tool='SymPy', verified=True,
             source_sha256='a0fd1e05505c01942fd64d273ee8c565867f56cb8158fde1f8fdae263aaea8a9',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
