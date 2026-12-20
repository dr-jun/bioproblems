"""Equations 1–3 and STAR Methods, explicit solutions and sensitivity equations for models 1–3. https://pmc-oa-opendata.s3.amazonaws.com/PMC10690559.1/PMC10690559.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

t,d,b,c,X,M,Y,a=s.symbols('t d b c X M Y a',positive=True)
z=s.symbols('z')
for name,i,j,k in [('distinct',d,b,c),('first pair',d,d,c),('second pair',d,b,b),('outer pair',d,b,d),('triple',d,d,d)]:
    B=X/(z+i)
    m=(M+i*B)/(z+j)
    p=(Y+j*m)/(z+k)
    def inv(r):
        return s.cancel(s.inverse_laplace_transform(s.apart(r,z),z,t))
    U,V,W=map(inv,[B,m,p])
    check(name+' initials',all(s.simplify(x.subs(t,0)-x0)==0 for x,x0 in [(U,X),(V,M),(W,Y)]))
    check(name+' three equations',all(s.simplify(e)==0 for e in [U.diff(t)+i*U,V.diff(t)+j*V-i*U,W.diff(t)+k*W-j*V]))
    if name=='triple':
        check('missing linear contribution',s.simplify(W-(Y+d*M*t+d*d*X*t*t/2)*s.exp(-d*t))==0)
        check('nonzero residual without it',s.simplify((W-d*M*t*s.exp(-d*t)).diff(t).subs(t,0)+d*Y-d*M)==-d*M)
B=X/(z+d)
m=(M+d*B)/(z+b)
p=(Y+b*m)/(z+c)
for species,source,loss in [(Y/(z+c),0,c),((Y+d*B)/(z+c),d*B,c),(p,b*m,c)]:
    output=a*species
    for arg in [X,M,Y,d,b,c,a]:
        err=(z+loss)*output.diff(arg)+output*loss.diff(arg)-(a*(Y+source)).diff(arg)
        check('sensitivity recurrence '+str(arg),s.cancel(err)==0)
check('negative derivative',s.simplify((a*Y*s.exp(-c*t)).diff(c)+t*a*Y*s.exp(-c*t))==0)
for rate,scale in [(2,s.Rational(1,2)),(3,s.Rational(2,3))]:
    val=a*p
    val=val.subs({X:1,d:1,c:33,b:rate,a:scale,Y:1/(33*scale),M:s.Rational(1,rate-1)})
    check('same fixed-clearance output '+str(rate),s.cancel(val-(s.Rational(1,33)+1/(z+1))/(z+33))==0)

result=dict(problem_id="modeling-early-treatment-response-isci2023108271",tool="SymPy",verified=True,checks=checks,source_sha256="ab81d16fc05bf11256a1c10a7e4350e90459c9178f8a44ea699a2160ac0abc53")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
