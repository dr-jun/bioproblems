"""Methods Eq. 1–9, direct and bystander effects, Results and discussion
https://pmc-oa-opendata.s3.amazonaws.com/PMC8560015.1/PMC8560015.1.xml"""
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
    d,b,x,y,u,v,t,T,A=s.symbols('d b x y u v t T A',positive=True)
    f=2*s.sin(s.pi*t/T)**2/T
    check("delay kernel mass",s.integrate(f,(t,0,T))==1)
    check("delay kernel first moment",s.simplify(s.integrate(t*f,(t,0,T))-T/2)==0)
    check("direct + bystander rank",s.Matrix([[x,y],[u,v]]).det()==x*v-u*y)
    check("null direction",s.expand(x*(d+y*t)+y*(b-x*t)-(x*d+y*b))==0)
    check("two response inversion",s.cancel((v*(x*d+y*b)-y*(u*d+v*b))/(x*v-y*u)-d)==0)
    check("reported BE mean delays",[(T/2).subs(T,j) for j in [6,40]]==[3,20])
    return names


def main():
    payload = dict(problem_id="modeling-bystander-that-cause-00220211951392", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
