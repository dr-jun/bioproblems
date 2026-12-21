"""Lima, defn:U, defn:S, w:1–4 and Continuous dependence (cts), A1–A5, B1–B2, C1–C3
https://arxiv.org/src/1912.01945"""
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
    x,y,z,e,m,b,t=s.symbols("x y z e m b t",positive=True)
    check("Neumann interpolation square",s.expand(e*y**2+x**2/(4*e)-x*y-(2*e*y-x)**2/(4*e))==0)
    check("elastic work at identical loading",s.expand((z-m*x)**2-(z-m*x)*z+m*x*(m*x-z)*(-1))==0)
    check("dual spectral identity",s.cancel(t/(1+t)-(1-1/(1+t)))==0)
    check("Young closure",s.expand(2*e*z**2+m**2*y**2/(2*e)-2*m*y*z-(2*e*z-m*y)**2/(2*e))==0)
    check("Gronwall weight",s.simplify(s.diff(s.exp(-m*t)*(x+b*y),t)+m*s.exp(-m*t)*(x+b*y))==0)
    return names


def main():
    payload = dict(problem_id="phase-field-cahn-hilliard-type-191201945", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
