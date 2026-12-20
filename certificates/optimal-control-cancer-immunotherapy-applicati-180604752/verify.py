"""arXiv 1806.04752, eq.ACI.KP through eq.ACI.optimality, lines 154–219
https://arxiv.org/src/1806.04752"""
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
    x,y,z,a,b,c,g,h,j,p,q,m,n,r,w,B,u,L,M,N=s.symbols('x y z a b c g h j p q m n r w B u L M N')
    f=c*y-m*x+p*x*z/(g+z)+w*u
    v=r*y*(1-b*y)-a*x*y/(h+y)
    k=q*x*y/(j+y)-n*z
    H=x-y+z-B*u**2/2+L*f+M*v+N*k
    grad=[1+L*(-m+p*z/(g+z))-M*a*y/(h+y)+N*q*y/(j+y),-1+c*L+M*(r-2*r*b*y-a*h*x/(h+y)**2)+N*q*j*x/(j+y)**2,1+L*p*g*x/(g+z)**2-n*N,w*L-B*u]
    for t,G in zip([x,y,z,u],grad):check('Hamiltonian '+str(t),s.cancel(s.diff(H,t)-G)==0)
    check('terminal gradient',s.Matrix([-a*y]).jacobian([x,y,z])==s.Matrix([[0,-a,0]]))
    check('strict cost gap',s.simplify(H.subs(u,w*L/B)-H-B*(u-w*L/B)**2/2)==0)
    check('multiplicative tumor field',s.simplify(v-y*(r*(1-b*y)-a*x/(h+y)))==0)
    return names


def main():
    payload = dict(problem_id="optimal-control-cancer-immunotherapy-applicati-180604752", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
