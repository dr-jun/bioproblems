"""Sunassee et al., (1), fraction update immediately after (1), alpha/beta constraint, (2) and Bayesian fitting.
https://pmc-oa-opendata.s3.amazonaws.com/PMC7081883.1/PMC7081883.1.xml"""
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
    x,y,g,h,L,M,r,w,t,n=s.symbols("x y g h L M r w t n",positive=True)
    flow=L*x*r/(L+x*(r-1))
    check("logistic time step",s.simplify(r*flow.diff(r)-flow*(1-flow/L))==0)
    check("growth odds ratio",s.cancel(flow/(L-flow)-r*x/(L-x))==0)
    f=lambda a:g*(1-a/L)
    check("two jumps identify efficacy",s.cancel((y*f(x)-x*f(y))/(y-x)-g)==0)
    check("two jumps identify reciprocal capacity",s.cancel((f(x)-f(y))/(y-x)-g/L)==0)
    check("saturation endpoint",s.simplify(f(L))==0)
    check("printed ranking",s.diff(2*h-2*s.log(w/n),w)==-2/w)
    check("Gaussian profile",s.diff(n*s.log(w/n)+2*h,w)==n/w)
    check("opposite rankings at equal k",s.simplify(-2*s.log(4))<0 and 4*s.log(4)>0)
    return names


def main():
    payload = dict(problem_id="proliferation-saturation-index-adaptive-baye-00220191589013", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
