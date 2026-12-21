"""Methods, Ising energy model and resolution scaling Eqs. (1)–(12), prostate data
https://pmc-oa-opendata.s3.amazonaws.com/PMC12458594.2/PMC12458594.2.xml"""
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
    x,e,z,v,r=s.symbols('x e z v r',positive=True)
    y=s.symbols("y",real=True)
    f=s.exp(-e*(y-z))
    check("printed moving boundary",s.simplify(r*f/(r/f)-s.exp(-2*e*(y-z)))==0)
    check("corrected boundary",s.simplify(r*f/(r*f)-1)==0)
    check("jump diffusion",s.cancel((r*x)**2/(r**2*v)-x**2/v)==0)
    check("escape matching",s.simplify(s.exp(-e*((z-4*s.log(r)/e)-z))/r**4)==1)
    check("printed counterexample",s.simplify((f**2).subs({e:1,y:z+s.log(2)}))==s.Rational(1,4))
    check("coarsening limit",s.simplify((z-4*s.log(r)/e).subs(r,s.exp(e*z/4)))==0)
    return names


def main():
    payload = dict(problem_id="ising-energy-model-stochastic-pmid41001577", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
