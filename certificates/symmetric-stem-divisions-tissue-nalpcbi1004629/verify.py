"""Fig. 3, Methods Eqs. (13)–(36), mixed and asymmetric steady states
https://pmc-oa-opendata.s3.amazonaws.com/PMC4689538.1/PMC4689538.1.xml"""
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
    from itertools import product
    L,x,y,u,v,t=s.symbols("L x y u v t")
    A=s.Matrix([[-2*L*t*x,-2*L*t*y],[2*L*t*x+u,2*L*t*y+v]])
    D=u*y-v*x
    B=2*L*t*(x-y)-v
    check("trace and determinant",s.expand(A.trace()+B)==s.expand(A.det()-2*L*t*D)==0)
    M=s.zeros(2)
    for w,r in [((-1,2),L*t/2),((1,0),L*t/2),((0,1),L*(1-t)),((0,-1),L)]:
        M+=s.Matrix(w)*s.Matrix(w).T*r
    I=(2*L*t*D+v**2+8*L**2*t*y**2)/(4*B*D)
    J=(2*L*(2+t)*D+u**2+8*L**2*t*x**2)/(4*B*D)
    C=s.cancel((1-4*x*I)/(4*y))
    check("no singular control denominator in reduced covariance",s.cancel(C*4*B*D).is_polynomial(x,y,u,v,L,t))
    V=s.Matrix([[I,C],[C,J]])
    check("Lyapunov identities including zero derivatives",(A*V+V*A.T+M).applyfunc(s.cancel)==s.zeros(2))
    check("two gradients",all(s.cancel(2*B**2*D*w.diff(t)-L*z*(v-u-4*L*y))==0 for w,z in [(I,y*v),(J,x*u-D)]))
    check("Eq.29 direction fails",(B.subs({L:1,x:0,y:1,v:-1,t:s.Rational(1,4)})>0) and s.Rational(1,4)<s.Rational(1,2))
    def possible(a,b,c,d):
        return (c*b>0 or d*a<0) and (a>0 or b<0 or d<0)
    minimal=[]
    for r in product([-1,0,1],repeat=4):
        if not possible(*r): continue
        if all(not possible(*w) for w in product(*[{0,i} for i in r]) if w!=r): minimal.append(r)
    check("minimal feedback sign patterns",set(minimal)=={(0,-1,-1,0),(1,0,0,-1),(0,1,1,-1),(-1,-1,0,1),(1,1,1,0)})
    return names


def main():
    payload = dict(problem_id="symmetric-stem-divisions-tissue-nalpcbi1004629", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
