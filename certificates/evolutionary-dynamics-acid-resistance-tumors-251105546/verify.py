"""Algebraic verification. eq:model through eq:avgdeath, equilibria and numerical simulations, regimes A and B"""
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

from math import isqrt
x,h,n,m,v,S,r,d,g,b,k,p,z = s.symbols("x h n m v S r d g b k p z")
fx=x*(1-x)*S+m*(1-x)-v*x
zero("odds",fx-x*(1-x)*(S+m/x-v/(1-x)))
zero("root derivative",s.diff(fx,x).subs(S,v/(1-x)-m/x)+v*x/(1-x)+m*(1-x)/x)
B=m+v-S
zero("discriminant",B**2+4*m*S-((S+m-v)**2+4*m*v))
zero("quadratic",fx.subs(x,2*m/(B+s.sqrt(B**2+4*m*S))).simplify())
zero("terminal equilibrium",r*n*(1-n)-d*n-r*n*(1-d/r-n))
zero("acid balance",(p*n*(1+b*x)*k/(k+h)-g*(h-1)/(1+n/4))*(k+h)*(1+n/4)
     -p*n*(1+b*x)*k*(1+n/4)+g*(h-1)*(k+h))
check("printed normalized root",(s.sqrt(5)+3)/2>1)
check("printed limit",1-1/Q(1,2)<0<1-Q(1,2))
# h=2, K=1, h50=2, alpha=1, beta=0, dmax=2, r=1, protection=1/2,
# eta=1/4, gamma=3/16, nu=0, x=1 and n=1/2.
check("sufficient not necessary", Q(1,2)<1 and 1-(1-Q(1,2))*2*Q(1,2)==Q(1,2))
zero("positive witness",Q(1,2)*(1+Q(1,8))-Q(3,16)*3)
check("wrong factor",Q(1,2)*(1-Q(1,2))!=Q(3,16)*3)

# Closed rational intervals; outward rounding to avoid explosive denominators.
scale=10**16
class I:
    def __init__(self,l,u=None):
        self.l=Q(s.floor(scale*Q(l)),scale)
        self.u=Q(s.ceiling(scale*Q(l if u is None else u)),scale)
        assert self.l<=self.u
    def __add__(self,b):
        b=box(b)
        return I(self.l+b.l,self.u+b.u)
    __radd__=__add__
    def __neg__(self): return I(-self.u,-self.l)
    def __sub__(self,b): return self+(-box(b))
    def __rsub__(self,b): return -self+b
    def __mul__(self,b):
        b=box(b)
        a=[x*y for x in (self.l,self.u) for y in (b.l,b.u)]
        return I(min(a),max(a))
    __rmul__=__mul__
    def inv(self):
        assert self.l>0
        return I(1/self.u,1/self.l)
    def __truediv__(self,b): return self*box(b).inv()
    def __rtruediv__(self,b): return self.inv()*b
    def sqrt(self):
        assert self.l>=0
        def fl(q): return isqrt(int(q*scale**2))
        return I(Q(fl(self.l),scale),Q(fl(self.u)+1,scale))
def box(a): return a if isinstance(a,I) else I(a)
def exp_bound(t):
    # Positive Taylor series. Tail ratios from term 41 on are below 1/2.
    assert 0<=t.l<=t.u<10
    u=ans=I(1)
    for j in range(1,41):
        u=u*t/j
        ans=ans+u
    return ans+I(0,2*(u*t/41).u)
def data(h,mu,phi,gamma,power):
    w=h*2/9
    w=w*w*(w.sqrt() if power==5 else 1)
    D=I('0.08')*w/(1+w)
    L=1/(1+exp_bound((I('3.5')-h)*9/2))
    S=L/5-I('0.02')+phi*D
    m=mu*h*h
    v=I('.0003')
    B=m+v-S
    x=2*m/(B+((S+m-v)*(S+m-v)+4*m*v).sqrt())
    n=1-(1-phi*x)*D/I('.03')
    residual=n*(1+x/2)*I('.3')/(3+h)-gamma*(h-1)/(1+n/4)
    # Jacobian at equilibrium, n>0.
    Dh=power*D*(1-D/I('.08'))/(2*h)
    Sh=I('.9')*L*(1-L)+phi*Dh
    a=(1-2*x)*S-m-v
    b=x*(1-x)*Sh+2*mu*h*(1-x)
    c=n*I('.15')/(3+h)
    d=-n*(1+x/2)*I('.3')/((3+h)*(3+h))-gamma/(1+n/4)
    e=(1+x/2)*I('.3')/(3+h)+gamma*(h-1)/(4*(1+n/4)*(1+n/4))
    f=phi*D*n
    j=-(1-phi*x)*Dh*n
    k=-I('.03')*n
    A=-a-d-k
    B=a*d-b*c+a*k+d*k-e*j
    C=-a*(d*k-e*j)+b*(c*k-e*f)
    return residual,x,n,A,B,C
def audit(tag,mu,phi,gamma,seeds,power=5):
    pars=(I(mu),I(phi),I(gamma),power)
    for i,start in enumerate(seeds):
        name=tag+' '+str(i)
        u=Q(start)
        lo=u-Q(1,5000)
        hi=u+Q(1,5000)
        sign=1 if i!=1 else -1
        def direction(h):
            f=data(I(h),*pars)[0]*sign
            if f.l>0: return 1
            assert f.u<0
            return -1
        check(name+' IVT',direction(lo)==1 and direction(hi)==-1)
        for _ in range(16):
            mid=(hi+lo)/2
            if direction(mid)>0: lo=mid
            else: hi=mid
        _,x,n,A,B,C=data(I(lo,hi),*pars)
        check(name+' interior',0<x.l<=x.u<1 and 0<n.l<=n.u<1)
        if i==1:
            check(name+' positive real eigenvalue',C.u<0)
        else:
            check(name+' Hurwitz',min(A.l,B.l,C.l,(A*B-C).l)>0)
        checks[name+' brackets h,x,n']=[[str(o.l),str(o.u)] for o in (I(lo,hi),x,n)]
grid=Q('0.018')+Q('0.020')*45/49
audit('A','.00005','.70',grid,['2.1772','2.8076','2.9249'])
audit('B grid','.0008',Q('.3')+Q('.68')*22/49,grid,['2.4309','2.5988','2.8210'])
audit('B extended','.0008','.95','.055',['2.1584','2.3948','2.6670'])
for H,X,N,G in [('2.5','.523','.882','.023'),('2.1','.322','.882','.032')]:
    for power in (4,5):
        h=I(Q(H)-Q('.1'),Q(H)+Q('.1'))
        x=I(Q(X)-Q('.001'),Q(X)+Q('.001'))
        n=I(Q(N)-Q('.001'),Q(N)+Q('.001'))
        check('reported acid drift '+H+' '+str(power),
              (n*(1+x/2)*I('.3')/(3+h)-I(G)*(h-1)/(1+n/4)).l>0)

out = dict(problem_id='evolutionary-dynamics-acid-resistance-tumors-251105546', tool='SymPy', checks=checks, verified=True,
           source_sha256='d1debd63d59e2de631934ac60506622df8f5a94ebad1ac07d57028e742c49ac7', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
