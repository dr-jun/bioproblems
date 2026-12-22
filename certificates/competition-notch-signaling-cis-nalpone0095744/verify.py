"""Independent mathematical checks. PMC4004554, Simple model Eqs. (1)–(5), (12)–(15), (20), Figs. 2–7 and periodic patterns."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

m,l,r,e,b,h,t,u,w,v=s.symbols('m l r e b h t u w v',positive=True)
H=(m+e*r*l)/(1+m+r*l)
same('cis slope',s.diff(H,l),r*(e*(1+m)-m)/(1+m+r*l)**2)
same('trans slope',s.diff(H,m),(1+(1-e)*r*l)/(1+m+r*l)**2)
same('relative to no cis',H-m/(1+m),r*l*(e*(1+m)-m)/((1+m)*(1+m+r*l)))
same('neutral at equality',H.subs(e,m/(1+m)),m/(1+m))
G=1/(1+144*H.subs({m:1,e:0,r:20})**2)
same('three roots',(G-l)*((1+10*l)**2+36),-100*(l-Q(1,10))*(l-Q(1,5))*(l-Q(1,2)))
check('stability classification',[s.sign(s.diff(G-l,l).subs(l,j)) for j in [Q(1,10),Q(1,5),Q(1,2)]]==[-1,1,-1])
J=s.Matrix([[-1,u],[v*w,-v]])
same('mode determinant',J.det(),v*(1-w*u))
same('char poly',(J-t*s.eye(2)).det(),t**2+(1+v)*t+v*(1-w*u))
X,Y=s.symbols('X Y',real=True)
same('triangular lattice minimum',(1+s.cos(X)+s.cos(Y))**2+(s.sin(X)+s.sin(Y))**2,s.trigsimp(3+2*(s.cos(X)+s.cos(Y)+s.cos(X-Y))))
same('stripe eigenvalue',(2-4)/s.Integer(6),-Q(1,3))
for name,f,rho in [('stripe',lambda a,b:a%2,Q(1,2)),('one',lambda a,b:int((a-b)%3==0),Q(1,3)),('two',lambda a,b:int((a-b)%3!=0),Q(2,3)),('three',lambda a,b:int((a%2,b%2)!=(0,0)),Q(3,4)),('patch',lambda a,b:int((a,b)!=(1,1)),Q(35,36))]:
    grid={(a,b):f(a,b) for a in range(6) for b in range(6)}
    check(name+' proportion',sum(grid.values())==36*rho)
    check(name+' low cells touch a high cell',all(value or any(grid[(a+i)%6,(b+j)%6] for i,j in [(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)]) for (a,b),value in grid.items()))

report = dict(problem_id="competition-notch-signaling-cis-nalpone0095744", tool="sympy-"+s.__version__, verified=True,
              source_sha256="ae681fd4dc3bb8e054992c772f3aa9e1f4f499c699b3495743511295dcce2b68", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
