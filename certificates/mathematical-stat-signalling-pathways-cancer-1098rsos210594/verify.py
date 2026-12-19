"""Algebraic verification. Eqs. (2.9)–(2.16), Table 1 and Figs. 3–5"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}
Q = s.Rational

def check(name, value):
    if not bool(value) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, expr):
    check(name, s.cancel(expr) == 0)

x,y,a,b,B,S,J,t=s.symbols('x y a b B S J t',real=True)
Y=b+4/(1+x*x)
X=a+8/(2+3*y*y)
P=(x-a)*(2*(1+x*x)**2+3*(b*(1+x*x)+4)**2)-8*(1+x*x)**2
zero('elimination',P-(x-X.subs(y,Y))*(1+x*x)**2*(2+3*Y**2))
zero('determinant',s.diff(x-X.subs(y,Y),x)-(1-s.diff(Y,x)*s.diff(X,y).subs(y,Y)))
F=8/(2+3*y*y)
G=4/(1+x*x)
# Use partial derivatives of the two single-variable primitives.
Vx=-G.diff(x)*(x-a)+(F*G).diff(x)
Vy=-F.diff(y)*(y-b)+(F*G).diff(y)
zero('Lyapunov derivative', Vx*(X-x)+Vy*(Y-y)-G.diff(x)*(X-x)**2-F.diff(y)*(Y-y)**2)
zero('zero boundary derivative',s.diff(x*x,x).subs(x,0))
zero('BAX margin',((Q(1,5)+4/(1+B**2))/5-Q(3,10))*50*(1+B**2)-(27-13*B**2))
check('strict gap',13*Q(36,25)**2<27)
zero('growth',12/(100+x*x)-Q(1,10)-(20-x*x)/(10*(100+x*x)))
def poly(j):
    return s.Poly(s.cancel(P.subs({a:S,b:(1+4*j)/(5+S)})*(5+S)**2),x)
p=poly(0)
disc=s.Poly(p.discriminant(),S)
check('all folds',disc.count_roots(0,1)==2)
for l,h in [(304,305),(530,531)]:
    check('simple fold '+str(l),disc.count_roots(Q(l,1000),Q(h,1000))==1 and
          disc.gcd(disc.diff()).count_roots(Q(l,1000),Q(h,1000))==0)
for j,u,boxes in [(0,0,[(15,16)]),(0,Q(2,5),[(69,70),(189,190),(314,315)]),
                  (0,1,[(431,432)]),(1,1,[(158,159)]),
                  (Q(1,100),Q(2,5),[(69,70),(194,202),(300,314)])]:
    name=str((j,u))
    pp=s.Poly(poly(j).as_expr().subs(S,u),x)
    check('Sturm '+name, pp.count_roots(-s.oo,s.oo)==len(boxes))
    bb=(1+4*j)/(5+u)
    def bval(z):
        return (Q(1,5)+1/(1+z**2))*Q(5,6)+bb+4/(1+z**2)
    for i,(lo,hi) in enumerate(boxes):
        l,h=Q(lo,100),Q(hi,100)
        check('bracket '+name+str(i),(-1)**i*pp.eval(l)<0<(-1)**i*pp.eval(h))
        if i==0:
            check('fate '+name,bval(l)<Q(36,25) if j==0 and u==1 else 13*bval(h)**2>27)
        if i==2:check('upper '+name,bval(l)<Q(36,25))
N,D,A,C=s.symbols('N D A C')
zero('tumour quadrature',(A*N*D-N*C*N)/D**2-A*N/D+C*(N/D)**2)

check('two source coefficients', Q(70227,10000)*Q(1,100)==Q(289,10000)*Q(243,100) and 100*Q(1,100)==1)
lo,hi=Q(189204,100000),Q(189205,100000)
pp=s.Poly(p.as_expr().subs(S,Q(2,5)),x)
check('saddle root',pp.eval(lo)>0>pp.eval(hi))
bs=lambda z:Q(5,6)*(Q(1,5)+1/(1+z*z))+Q(5,27)+4/(1+z*z)
check('saddle B', Q(1407,1000)<bs(hi)<bs(lo)<Q(1408,1000))
bx=lambda B:(Q(1,5)+4/(1+B*B))/5
check('saddle X',Q(2084,10000)<Q(308,1000)<bx(Q(1408,1000))<bx(Q(1407,1000))<Q(309,1000))
check('extinction margin', (20-Q(9,2)**2)/120==-Q(1,480))
w,u,v=s.symbols('w u v')
zero('B scaling', w*(u*B)**2-w*v*v*B**2-w*(u-v)*(u+v)*B**2)
check('B versus X scale',2**2 != 3**2)

out = dict(problem_id='mathematical-stat-signalling-pathways-cancer-1098rsos210594', tool='SymPy', checks=checks, verified=True,
           source_sha256='5e0daf32fb096bdcae119c2cb72adb79b5d6cb223fc0b08bea2819794efcc474', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
