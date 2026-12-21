"""Methods, modelling chimerism in seven lineages and coefficient of variation in linear and feedback compartments
https://pmc-oa-opendata.s3.amazonaws.com/PMC13278965.1/PMC13278965.1.xml"""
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
    a,b,t,u,d,z=s.symbols('a b t u d z',positive=True)
    m=u*(1-s.exp(-a*t))
    f=u+(d-u-u*a*t)*s.exp(-a*t)
    check("middle HSC",s.simplify(m.diff(t)-a*(u-m))==0)
    check("downstream HSC",s.simplify(f.diff(t)-a*(m-f))==0 and f.subs(t,0)==d)
    check("permanent component",s.limit(f,t,s.oo)==u)
    check("equal rates no singularity",s.integrate(b*s.exp(-b*(t-z))*s.exp(-b*z),(z,0,t))==b*t*s.exp(-b*t))
    g,k=s.symbols('g k',positive=True)
    e=(g+s.sqrt(g**2+4*k*u))/(2*k)
    check("feedback equilibrium",s.simplify(g*e-k*e**2+u)==0)
    check("log sensitivity",s.simplify(u*e.diff(u)/e-(k*e-g)/(2*k*e-g))==0)
    return names


def main():
    payload = dict(problem_id="kinetics-haematopoiesis-reveals-extrinsic-re-41556026019580", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
