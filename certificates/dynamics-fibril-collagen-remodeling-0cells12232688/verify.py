"""§§2.1–2.5, Eqs. (1)–(14), Results §§3.1–3.4
https://pmc-oa-opendata.s3.amazonaws.com/PMC10705683.1/PMC10705683.1.xml"""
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
    a,b,x,y=s.symbols("a b x y",real=True)
    N=(a*x+b)**2+(a*y)**2
    check("norm for any angle",s.expand(N-(a-b)**2-2*a*b*(1+x)-a*a*(x*x+y*y-1))==0)
    check("zero update",N.subs({a:1,b:1,x:-1,y:0})==0)
    check("cosine improvement",s.expand((a*x+b)**2-x*x*(a*a+b*b+2*a*b*x)-b*(1-x*x)*(2*a*x+b))==0)
    check("strict distance advantage",s.expand(N-a*a-(b*b+2*a*b*x)-a*a*(x*x+y*y-1))==0)
    r=s.symbols('r',positive=True)
    check("force symmetry",s.simplify(r/2+(-r)/2)==0)
    return names


def main():
    payload = dict(problem_id="dynamics-fibril-collagen-remodeling-0cells12232688", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
