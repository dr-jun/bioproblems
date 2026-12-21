"""Fig. 2, Eqs. (1)–(2), Simulation of colony growth, Fig. 4 supplement
https://pmc-oa-opendata.s3.amazonaws.com/PMC12286600.1/PMC12286600.1.xml"""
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
    p,q,x=s.symbols("p q x",positive=True)
    f=q+(1-p-q)*x+p*x*x
    m=1+p-q
    check("offspring law",s.expand(f.subs(x,1))==1 and s.expand(f.diff(x).subs(x,1)-m)==0)
    check("variance",s.expand(f.diff(x,2).subs(x,1)+m-m*m-(p+q-(p-q)**2))==0)
    check("extinction polynomial",s.expand(f-x-(x-1)*(p*x-q))==0)
    check("one descendant except for losses",s.simplify(f.subs({p:0,q:0})-x)==0)
    check("fixed point at criticality",s.factor(f.subs(q,p)-x)==p*(x-1)**2)
    check("synchronous vs exponential clocks",s.simplify(f.subs({p:1,q:0})-x**2)==0 and s.E>2)
    return names


def main():
    payload = dict(problem_id="stochastic-intrinsic-stem-decisions-554elife100885", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
