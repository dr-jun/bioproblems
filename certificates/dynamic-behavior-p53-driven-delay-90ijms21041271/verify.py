"""Exact checks. PMC7072921, Table 1, §3.2 and Figs. 5–6, delay characteristic equation. https://pmc.ncbi.nlm.nih.gov/articles/PMC7072921/"""
from pathlib import Path
import hashlib
import json
import sympy as s

checks = []
def check(name, expr):
    v = s.simplify(expr)
    if v != 0:
        raise ArithmeticError((name, v))
    checks.append(dict(identity=name, residual=str(v)))

# Construct an exact equilibrium for Fig. 5's feedback-off subfamily.
Q = s.Rational
x,y = s.Integer(1), Q(7,10)
X,Y,K,L = Q(3,100),Q(3,10),Q(87,100),Q(87,10000)
M = Q(33,10)*70/31
h,f = Q(7,10)*x/(x+X),Q(14,100)*y/(y+Y)
z = (Q(1,5)-x/50)/(h+f)
A = (y/5+f*z+M*y/(y+L))*(x+K)/(15*x)
d = (Q(2,1000)+Q(24,1000)*y**4/(1+y**4))/z
J = A*(Q(1,20)/(d-Q(3,1000))-1)
assert 0<A<10 and J>0 and z>0
check("p53 mass", Q(1,5)-x/50-z*(h+f))
check("active p53", 15*A*x/(x+K)-y/5-f*z-M*y/(y+L))
check("Mdm2", Q(2,1000)+Q(24,1000)*y**4/(1+y**4)-z*(Q(3,1000)+A/20/(A+J)))
check("SIRT1", Q(42,100)*Q(10,62)-Q(3,100)*Q(70,31))
c=15*A*K/(x+K)**2
a=c+Q(1,50)+Q(7,10)*z*X/(x+X)**2
b=Q(1,5)+M*L/(y+L)**2
e=b+Q(14,100)*z*Y/(y+Y)**2
g=Q(96,1000)*y**3/(1+y**4)**2
u,v=s.symbols('u v')
r,q,w,t=a*e-b*c,a+e,g*(a*f+c*h),g*f
mat=s.Matrix([[u+a,-b,h],[-c,u+e,f],[0,-g*v,u+d]])
check("delay determinant", mat.det()-(u+d)*(u**2+q*u+r)-(w+t*u)*v)
assert (q+d)*(r+d*q+t)>d*r+w>0
F=(d**2+u)*((r-u)**2+q**2*u)-w**2-t**2*u
assert [s.sign(k) for k in s.Poly(F,u).all_coeffs()]==[1,1,1,-1]
lo,hi=Q(121,1000),Q(122,1000)
assert F.subs(u,lo**2)<0<F.subs(u,hi**2)
for _ in range(55):
    mid=(lo+hi)/2
    if F.subs(u,mid**2)>0:
        hi=mid
    else:
        lo=mid
check("single transverse frequency", int(not (F.subs(u,lo**2)<=0<F.subs(u,hi**2))))
# Rational directed rounding to a fixed lattice. Complex rectangles via pairs.
D=10**23
class Box:
    def __init__(self, l, h=None):
        self.l=s.floor(l*D)/D
        self.h=s.ceiling((h if h is not None else l)*D)/D
    def __add__(self,o):
        return Box(self.l+o.l,self.h+o.h)
    def __neg__(self):
        return Box(-self.h,-self.l)
    def __mul__(self,o):
        p=[i*j for i in (self.l,self.h) for j in (o.l,o.h)]
        return Box(min(p),max(p))
    def inv(self):
        assert self.l>0
        return Box(1/self.h,1/self.l)
class Z:
    def __init__(self, x, y=0):
        self.x=x if isinstance(x,Box) else Box(x)
        self.y=y if isinstance(y,Box) else Box(y)
    def __add__(self,o):
        o=complex_box(o)
        return Z(self.x+o.x,self.y+o.y)
    __radd__=__add__
    def __neg__(self):
        return Z(-self.x,-self.y)
    def __sub__(self,o):
        return self+-complex_box(o)
    def __mul__(self,o):
        o=complex_box(o)
        return Z(self.x*o.x+-(self.y*o.y),self.y*o.x+self.x*o.y)
    __rmul__=__mul__
    def conj(self):
        return Z(self.x,-self.y)
    def __truediv__(self,o):
        o=complex_box(o)
        k=(o.x*o.x+o.y*o.y).inv()
        return self*o.conj()*Z(k)
def complex_box(k):
    return k if isinstance(k,Z) else Z(k)
iw=Z(0,Box(lo,hi))
phase=-(iw+d)*(iw*iw+iw*q+r)/(iw*t+w)
assert phase.x.l>0 and phase.y.h<0
tan=(-phase.y)*phase.x.inv()
assert 0<tan.l<tan.h<1
tl=(tan.l-tan.l**3/3)/hi
th=(tan.h-tan.h**3/3+tan.h**5/5)/lo
assert 2<tl<th<3
tau=Z(Box(tl,th))
v3=phase*g/(iw+d)
V=[(iw+e+v3*f)/c,Z(1),v3]
W=[s0.conj() for s0 in V]
P=[Z(c),iw+a,-(iw*f+a*f+c*h)/(iw+d)]
def dot(p,q):
    return sum(i*j for i,j in zip(p,q))
def solve(lam,ph,R):
    # Eliminate row 2 for x and row 3 for z before solving row 1.
    den=(lam+d)*((lam+a)*(lam+e)-b*c)+(lam*t+w)*ph
    y1=((R[0]*c+(lam+a)*R[1])*(lam+d)-((lam+a)*f+c*h)*R[2])/den
    z1=(R[2]+ph*g*y1)/(lam+d)
    return [((lam+e)*y1+z1*f-R[1])/c,y1,z1]
def mm(n,x,k):
    return (-1)**(n+1)*s.factorial(n)*k/(x+k)**(n+1)
def tensor(vec,ph):
    n=len(vec)
    def prod(i):
        return s_prod([v[i] for v in vec])
    def deg(i,p,k):
        return prod(i)*(z*mm(n,p,k))+sum(v[2]*s_prod([o[i] for j,o in enumerate(vec) if l!=j]) for l,v in enumerate(vec))*mm(n-1,p,k)
    trans=prod(0)*(15*A*mm(n,x,K))-prod(1)*(M*mm(n,y,L))
    return [-trans-deg(0,x,X)*Q(7,10),trans-deg(1,y,Y)*Q(14,100),
            prod(1)*ph*(Q(24,1000)*s.diff(u**4/(1+u**4),u,n).subs(u,y))]
def s_prod(seq):
    p=Z(1)
    for el in seq:
        p=p*el
    return p
H11=solve(Z(0),Z(1),tensor([V,W],Z(1)))
H20=solve(iw*2,phase*phase,[o/2 for o in tensor([V,V],phase*phase)])
R=[i/2+j+k for i,j,k in zip(tensor([V,V,W],phase),tensor([V,H11],phase),tensor([W,H20],phase))]
normal=dot(P,R)/dot(P,[V[0],V[1],V[2]+tau*g*phase])
check("2.442 < first delay < 2.448", int(not (Q(2442,1000)<tl and th<Q(2448,1000))))
check("-0.152 < real cubic amplitude coefficient < -0.151",
      int(not (-Q(152,1000)<normal.x.l<=normal.x.h<-Q(151,1000))))

payload = dict(problem_id="dynamic-behavior-p53-driven-delay-90ijms21041271", tool="SymPy", checks=checks,
               source_sha256="1e8689a2c3c73f4d6d6b1b343227043882dbefebd6d42d074a687920aa75d538", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
