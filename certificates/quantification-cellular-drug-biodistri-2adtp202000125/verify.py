"""Cellular drug biodistribution, Eq. (1), Fig. 1 and 2, derivation from total and free target.
https://pmc-oa-opendata.s3.amazonaws.com/PMC8114878.1/PMC8114878.1.xml"""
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
    T,F,B,D,k=s.symbols("T F B D k",positive=True)
    expr=(T/F-1)*k+T-F
    check("inverse on positive free pool",s.cancel(F*(expr-(T-F))-k*(T-F))==0)
    check("slope",s.cancel(expr.diff(F)+1+k*T/F**2)==0)
    check("vacancy endpoint",expr.subs(F,T)==0)
    poly=(T-B)*(D-B)-k*B
    check("symmetric discriminant",s.expand(s.discriminant(poly,B)-(T-D)**2-2*k*(T+D)-k**2)==0)
    check("total and free at zero Kd",s.factor(poly.subs({k:0,B:T}))==0)
    for t,d,c in [(1,0,1),(2,1,1),(1,2,1),(9,9,3),(5,2,0),(2,7,0),(2,2,0)]:
     bound=(t+d+c-s.sqrt((t+d+c)**2-4*t*d))/2
     check(f"physical root {t} {d} {c}",0<=bound<=min(t,d) and s.simplify(poly.subs({T:t,D:d,k:c,B:bound}))==0)
    return names


def main():
    payload = dict(problem_id="quantification-cellular-drug-biodistri-2adtp202000125", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
