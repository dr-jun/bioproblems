"""Methods, lymphocyte classification and spatial statistics, XML formula images 1–4
https://pmc-oa-opendata.s3.amazonaws.com/PMC4305416.1/PMC4305416.1.xml"""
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
    m,d,l,u=s.symbols('m d l u',positive=True)
    bic=lambda a,b:-2*a+b*s.log(m)
    check("opposite scoring convention",s.expand(-bic(l,d)-(2*l-d*s.log(m)))==0)
    check("penalized likelihood threshold",s.expand(bic(l+u,d+3)-bic(l,d)-(3*s.log(m)-2*u))==0)
    check("added component penalty",s.expand(bic(l,d+3)-bic(l,d)).subs(m,100000)>0)
    h=s.symbols('h',positive=True)
    check("concentrating density diverges",s.limit(1/(2*s.sqrt(2*s.pi)*h),h,0,dir='+')==s.oo)
    r=lambda a,b:(a*a+b*b)
    check("equal radial scores",r(3,4)==r(5,0)==r(-5,0)==25)
    check("different pair distances",r(3-5,4)==20 and r(3+5,4)==80)
    return names


def main():
    payload = dict(problem_id="modelling-spatial-heterogeneity-molecu-98rsif20141153", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
