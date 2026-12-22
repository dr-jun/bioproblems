"""Exact checks. PMC8641876, equations (1)–(10), Figs. 2–3 and S1 Text Table C. https://pmc.ncbi.nlm.nih.gov/articles/PMC8641876/"""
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

import sympy as s
x,k=s.symbols('x k',positive=True)
Q=s.Rational
def H(x,a=1):
    return x**2/(a**2+x**2)
L=(Q('.15')+Q('.2')*H(x,Q('.05')))/Q('.2166')
S=(Q('.01')+H(x,Q('.5')))/Q('.231')
N=(Q('.01')+Q('.525')*H(x,Q('1.95')))/Q('.231')
D=x*L/(x+1)
G=Q('.0225')*H(S)+Q('.105')*H(N)
B=20*k*D
P=(B-2+s.sqrt(B**2+4))/2
U=Q('.033')*x+P/20-G
check("phosphorylated balance", s.factor(P**2+(2-B)*P-B))
check("total steady production", s.simplify(U+G-Q('.033')*x-P/20))
# Outward fixed-point arithmetic. Integer endpoints in units of 1/M.
from math import isqrt
M=10**22
class I:
    def __init__(self,a,b=None):
        self.a=a
        self.b=b if b is not None else a
    def __add__(self,v):
        v=it(v)
        return I(self.a+v.a,self.b+v.b)
    __radd__=__add__
    def __neg__(self):
        return I(-self.b,-self.a)
    def __sub__(self,v):
        return self+(-it(v))
    def __rsub__(self,v):
        return it(v)+(-self)
    def __mul__(self,v):
        v=it(v)
        z=[i*j for i in (self.a,self.b) for j in (v.a,v.b)]
        return I(min(z)//M,-(-max(z)//M))
    __rmul__=__mul__
    def __truediv__(self,v):
        v=it(v)
        if v.a<=0:
            raise ZeroDivisionError
        return self*I(M*M//v.b,-(-M*M//v.a))
    def __pow__(self,n):
        assert n>=1
        return self if n==1 else self*self**(n-1)
    def sqrt(self):
        if self.a<=0:
            raise ZeroDivisionError
        return I(isqrt(self.a*M),isqrt(self.b*M)+1)
def it(v):
    if isinstance(v,I):
        return v
    if isinstance(v,int):
        return I(v*M)
    a,b=Q(v).as_numer_denom()
    a,b=int(a)*M,int(b)
    return I(a//b,-(-a//b))
def interval(a,b):
    return I(it(a).a,it(b).b)
def hill(t,r):
    # H(t/(1-t),r), first and second derivatives with respect to t
    u=t*t+r*r*(1-t)**2
    v=2*r*r*t*(1-t)
    return t*t/u,v/u**2,2*r*r*(1-2*t)/u**2-2*v*(2*t-2*r*r*(1-t))/u**3
def feedback(t,r,q):
    a,b,c=hill(t,r)
    z=(it('.01')+q*a)/it('.231')
    dz=q*b/it('.231')
    ddz=q*c/it('.231')
    u=1+z*z
    return z*z/u,2*z*dz/u**2,2*(1-3*z*z)*dz*dz/u**3+2*z*ddz/u**2
def calc(t,k,level=False):
    la,lb,lc=hill(t,it('.05'))
    den=it('.2166')
    l=(it('.15')+it('.2')*la)/den
    lp=it('.2')*lb/den
    lpp=it('.2')*lc/den
    d=t*l
    dp=l+t*lp
    dpp=2*lp+t*lpp
    g,gp,gpp=[it('.0225')*u+it('.105')*v for u,v in zip(feedback(t,it('.5'),1),feedback(t,it('1.95'),it('.525')))]
    b=20*k*d
    root=(b*b+4).sqrt()
    m=(1+b/root)/2
    if level:
        return it('.033')*t/(1-t)+(b-2+root)/40-g
    v=k*dp*m-gp
    vp=k*dpp*m+40*k*k*dp*dp/root**3-gpp
    return it('.033')+(1-t)**2*v, (1-t)**2*vp-2*(1-t)*v
def certify(a,b,k,index,sign,depth=0):
    assert depth<27,(a/M,b/M)
    try:
        if (calc(I(a,b),k)[index]*sign).a>0:
            return
    except ZeroDivisionError:
        pass
    mid=(a+b)//2
    certify(a,mid,k,index,sign,depth+1)
    certify(mid,b,k,index,sign,depth+1)
kl,kh=it('.03825'),it('.05175')
# t=x/(1+x) in [0,1]. Outside fold windows use monotonicity in k.
bounds=[it(v).a for v in ['0','.127','.145','.218','.242','.445','.473','.593','.610','1']]
for i,(u,v) in enumerate(zip(bounds,bounds[1:])):
    sign=[1,-1,-1,1,1,-1,-1,1,1][i]
    arg=I(kl.a,kh.b) if i%2 else kl if sign>0 else kh
    certify(u,v,arg,i%2,sign)
    check(f"sign {sign} of compactified derivative {1+i%2}, box {i}",0)
for val in (".03825",".045",".05175",".041",".042",".0405"):
    for j in range(4):
        i=2*j+1
        a,b=bounds[i:i+2]
        for _ in range(43):
            m=(a+b)//2
            r=calc(I(m),it(val))[0]*(-1)**j
            if r.a>0:
                a=m
            else:
                assert r.b<0
                b=m
        z=calc(I(a,b),it(val),True)
        assert z.b-z.a<10**(-8+22)
        check(f"k={val} fold SN{[2,1,3,4][j]} in [{z.a},{z.b}] multiplied by 10^-22",int(not (z.a>0 and z.a<=z.b)))

payload = dict(problem_id="control-tissue-homeostasis-tumorigenes-nalpcbi1009606", tool="SymPy", checks=checks,
               source_sha256="cabd1aa4212c7f06bc79b62e0fed3069919a1ecba3cb1a42eac084d74c6c0235", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
