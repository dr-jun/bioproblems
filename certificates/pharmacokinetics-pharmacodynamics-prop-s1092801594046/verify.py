"""Methods and Results, Eqs. (1)–(9) and parameter tables
https://pmc-oa-opendata.s3.amazonaws.com/PMC4355445.1/PMC4355445.1.xml"""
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
    V,L,a,b,r,q,z=s.symbols('V L a b r q z',positive=True)
    mat=s.Matrix([[V*z+L+a+b,-a,-b],[-a,a+z*a/r,0],[-b,0,b+z*b/q]])
    H=V*z+L+a*z/(z+r)+b*z/(z+q)
    check("reciprocal transfer",s.cancel(mat.inv()[0,0]*H-1)==0)
    check("elimination at zero",H.subs(z,0)==L)
    check("central volume at infinity",s.limit(H/z,z,s.oo)==V)
    check("first pole residue",s.cancel(s.limit((z+r)*H,z,-r)+r*a)==0)
    check("equal pole ambiguity",s.cancel(H.subs(q,r)-(V*z+L+(a+b)*z/(z+r)))==0)
    x,K=s.symbols('x K',positive=True)
    y=x/(K+x)
    check("effect odds",s.cancel(y/(1-y)-x/K)==0)
    return names


def main():
    payload = dict(problem_id="pharmacokinetics-pharmacodynamics-prop-s1092801594046", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
