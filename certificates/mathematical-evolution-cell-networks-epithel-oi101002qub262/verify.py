# PMC12806389 · Cases 1–3, Figs. 1 and 10, Eqs. (1), (8)–(10), parameter table
# https://pmc-oa-opendata.s3.amazonaws.com/PMC12806389.1/PMC12806389.1.xml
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

n=s.symbols('n',integer=True)
p=R(5,10**5)*R(7,5)**(n-6)
eq('division ratio',p.subs(n,n+1)/p,R(7,5))
for k in (6,7,35,36):
    val=p.subs(n,k)
    test('valence '+str(k),0<val<=1 if k<36 else val>1,val)
u,v,b,w=s.symbols('u v b w',real=True)
for sign in [1,-1]:
    U=sign*w*(u-v)-b*u
    V=sign*w*(v-u)-b*v
    eq('mass '+str(sign),U+V,-b*(u+v))
    eq('contrast '+str(sign),U-V,(sign*2*w-b)*(u-v))
    eq('quadratic '+str(sign),u*U+v*V,sign*w*(u-v)**2-b*(u**2+v**2))
eq('zero concentration derivative',(w*(v-u)-b*v).subs({u:1,v:0,w:1}),-1)
eq('corrected derivative',(-w*(v-u)-b*v).subs({u:1,v:0,w:1}),1)

payload=dict(problem_id='mathematical-evolution-cell-networks-epithel-oi101002qub262', tool='SymPy', verified=True,
             source_sha256='20ac382fa6a548a9bf925bf2399f27a3cd0d9a887693da631e16ab812fc46f55',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
