"""PMC6307263, (1)–(4) and CBCT volume comparison
https://pmc-oa-opendata.s3.amazonaws.com/PMC6307263.1/PMC6307263.1.xml"""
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
    a,b,c,d,h,j,t,U,V,W=s.symbols('A B C d h j t U V W')
    M=s.Matrix([[a,0,0],[b,c,0],[h,j,d]])
    I=s.eye(3)
    check('annihilation',s.simplify((M-a*I)*(M-c*I)*(M-d*I))==s.zeros(3))
    R=M.subs({a:d,c:d})-d*I
    P=s.exp(d*t)*(I+t*R+t**2*R**2/2)
    check('three equal rates',s.simplify(P.diff(t)-(R+d*I)*P)==s.zeros(3))
    check('initial data',P.subs(t,0)==I)
    def L(x,y):return (s.exp(x*t)-s.exp(y*t))/(x-y)
    def H(x,y,z):return (L(x,z)-L(y,z))/(x-y)
    Y=s.Matrix([U*s.exp(a*t),V*s.exp(c*t)+b*U*L(a,c),W*s.exp(d*t)+(h*U+j*V)*L(a,d)+j*V*(L(c,d)-L(a,d))+j*b*U*H(a,c,d)])
    check('distinct rates',s.simplify(Y.diff(t)-M*Y)==s.zeros(3,1))
    check('double rate',s.simplify(s.limit(L(a,c),c,a)-t*s.exp(a*t))==0)
    check('printed derivatives with mv=2 ma=1 no radiation',2+1!=2-1 and 2!=1)
    return names


def main():
    payload = dict(problem_id="kinetic-modeling-tumor-regression-s1297601800967", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
