"""IL-21 PK model, displayed equations (1)–(3) and supporting model description
https://pmc-oa-opendata.s3.amazonaws.com/PMC3182868.1/PMC3182868.1.xml"""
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
    w,a,d,b,x,r,p=s.symbols('w a d b x r p',positive=True)
    f=lambda z:w*z/(1+a*z)
    check("one direction slope",s.cancel(s.diff(f(x),x)-w/(1+a*x)**2)==0)
    check("reverse pole",s.simplify((1-a*x).subs(x,1/a))==0)
    check("reverse flow fails",f(-2/a)==2*w/a)
    check("lack of antisymmetry",s.cancel(f(x)+f(-x)+2*a*w*x**2/(1-a*a*x*x))==0)
    check("saturating loss",s.limit(d*x/(1+b*x),x,s.oo)==d/b)
    check("tissue ratio ambiguity",s.cancel((p/r)/(x+p/r)-p/(r*x+p))==0)
    check("dose response scaling",s.cancel(p/(r*x+p)-p/((r*2)*(x/2)+p))==0)
    return names


def main():
    payload = dict(problem_id="integrated-disease-pharmacokinetic-pha-nalpcbi1002206", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
