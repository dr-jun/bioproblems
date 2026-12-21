"""x1–x3, deterministic model, Figure 3 and BifCancer_r3
https://arxiv.org/src/1411.7896"""
import hashlib
import json
from pathlib import Path


def audit_model():
    import sympy as s
    names=[]
    def check(name, prop):
        if not bool(prop):
            raise ArithmeticError(name)
        names.append(dict(name=name, ok=True))
    x,t=s.symbols("x t")
    H=95*x**3-45*x**2-134*x+36
    y=1-5*x/2
    r=(2*x+5)*(1+x)/(10*x)
    g=(5-2*x**2)/(10*x*(1+x))
    J=s.Matrix([[-x,-x,-5*x/2],[-3*y/2,-3*y/5,0],[3*x*g/5,0,0]])
    _,a,b,c=J.charpoly(t).all_coeffs()
    check("Routh determinant",s.cancel((a*b-c)*200*(1+x)+3*x*H)==0)
    lo,hi=s.Rational(25846372,10**8),s.Rational(25846373,10**8)
    check("unique interior root and frequency",s.Poly(H,x).count_roots(0,s.Rational(2,5))==1 and H.subs(x,lo)>0>H.subs(x,hi) and s.cancel(b).subs(x,lo)>0)
    check("activation threshold",s.Rational(26862,10000)<r.subs(x,hi)<r.subs(x,lo)<s.Rational(26863,10000))
    # Exact arithmetic at H(x)=0 and j^2=-b(x). Store the coefficients of 1,j separately.
    def red(p):
        u,v=s.cancel(p).as_numer_denom()
        return s.rem(u*s.invert(v,H,x,domain=s.QQ),H,x,domain=s.QQ)
    b=red(b)
    class K:
        def __init__(self,p,q=0):self.u,self.v=red(p),red(q)
        def __add__(self,o):return K(self.u+o.u,self.v+o.v)
        def __neg__(self):return K(-self.u,-self.v)
        def __sub__(self,o):return self+-o
        def __mul__(self,o):return K(self.u*o.u-b*self.v*o.v,self.u*o.v+self.v*o.u)
        def conj(self):return K(self.u,-self.v)
        def __truediv__(self,o):
            z=self*o.conj()
            d=o.u**2+b*o.v**2
            return K(z.u/d,z.v/d)
    def dot(p,q):return sum((a*b0 for a,b0 in zip(p,q)),K(0))
    j=K(0,1)
    X,D,E,F,G=map(K,[x,3*y/2,3*y/5,3*x*g/5,5*x/2])
    q=[K(1),-D/(j+E),F/j]
    p=[K(1),-X/(j+E),-G/j]
    qb=[v.conj() for v in q]
    A=[[K(v) for v in row] for row in J.tolist()]
    check("right and left eigenvectors",all((v.u,v.v)==(0,0) for M,w in [(A,q),(list(zip(*A)),p)] for v in [dot(M[i],w)-j*w[i] for i in range(3)]))
    # Derivatives of f3=z*(r*x/(x+1)-x/5-1/2)
    g2,g3=-2*r/(1+x)**3,6*r/(1+x)**4
    def B(h,k):
        xx=h[0]*k[0]
        xy=h[0]*k[1]+h[1]*k[0]
        xz=h[0]*k[2]+h[2]*k[0]
        return [-K(2)*xx-xy-K(s.Rational(5,2))*xz,-K(s.Rational(6,5))*h[1]*k[1]-K(s.Rational(3,2))*xy,K(3*x*g2/5)*xx+K(g)*xz]
    C=[K(0),K(0),K(3*x*g3/5)+K(g2)*(q[2]+q[2]+qb[2])]
    h=B(q,qb)
    v0=h[2]/F
    v1=(-h[1]-D*v0)/E
    v2=(-h[0]-X*(v0+v1))/G
    v=[v0,v1,v2]
    h=B(q,q)
    z=j+j
    w0=(h[0]-X*h[1]/(z+E)-G*h[2]/z)/(z+X-X*D/(z+E)+G*F/z)
    w=[w0,(h[1]-D*w0)/(z+E),(h[2]+F*w0)/z]
    check("resolvent solves",all((u.u,u.v)==(0,0) for i in range(3) for u in [dot(A[i],v)-B(q,qb)[i],z*w[i]-dot(A[i],w)-h[i]]))
    L=(dot(p,[u-K(2)*a0+a1 for u,a0,a1 in zip(C,B(q,v),B(qb,w))])/dot(p,q)).u
    # Enclose the numerator of l1 termwise on the positive isolating interval.
    upper=sum(max(d0*lo**i,d0*hi**i) for (i,),d0 in s.Poly(L,x).terms())
    check("negative first Lyapunov coefficient",upper<0)
    return names


def main():
    payload = dict(problem_id="activation-effector-immune-cells-promotes-14117896", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
