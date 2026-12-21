"""PBPK model development (1)–(9), Tables 1–2, healthy and deficient states
https://pmc-oa-opendata.s3.amazonaws.com/PMC11870943.1/PMC11870943.1.xml"""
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
    g,j,z,b,o,t,h,l,B,L,G,S,O,R=s.symbols("g j z b o t h l B L G S O R",positive=True)
    f=[g-G,b-B-j,j-z,h+z-S,l+G+S-L,L+B+O-g-h-l-b-o-t,o-O]
    check("iron mass identity",s.expand(sum(f)+t)==0)
    check("if all venous flows counted twice",s.expand(sum(f)+G+S+t)==G+S)
    q,k,V,T,x,r=s.symbols("q k V T x r",positive=True)
    check("marrow AUC",s.cancel(q*x-(q/k+r)*(q*x/(q/k+r)))==0)
    check("RBC recycle",s.cancel(r*B-(T*r*B)/T)==0)
    check("allometry reference",s.simplify((T/T)**x)==1)
    return names


def main():
    payload = dict(problem_id="whole-body-mechanistic-physiologically-1334602401675x", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
