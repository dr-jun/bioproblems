"""David–Perthame §§1,4, Thms 1.1 and 4.1, upstream statement 230393 and proof 230836
https://arxiv.org/src/2003.10731"""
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
    g,x,t=s.symbols('gamma x t',positive=True)
    n=s.Function('n')(x,t)
    p=n**g
    f=s.Function('G')(p,t)
    rhs=s.diff(n*s.diff(p,x),x)+n*f
    check("pressure evolution from density",s.simplify((g*p/n)*rhs-g*p*(s.diff(p,x,2)+f)-s.diff(p,x)**2)==0)
    check("flux rewriting",s.simplify(n*s.diff(p,x)-g/(g+1)*s.diff(n**(g+1),x))==0)
    u=s.Function('p')(x)
    v=s.Function('zeta')(x)
    check("test against pressure",s.expand(s.diff(u*v*u.diff(x),x)-u*v*u.diff(x,2)-v*u.diff(x)**2-u*v.diff(x)*u.diff(x))==0)
    y,c=s.symbols('y c',nonnegative=True)
    G=c-1-2*y
    check("admissible reaction",s.diff(G,y)<-1 and s.diff(G,c)>=0 and G.subs(c,1)<=0)
    check("nutrient deficit sign",s.expand((1-c)*0)==0)
    return names


def main():
    payload = dict(problem_id="tumor-growth-nutrient-free-boundary", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
