"""In vitro PK/PD process and structural identifiability, Eqs. (1)–(7), Fig. 1
https://pmc-oa-opendata.s3.amazonaws.com/PMC10933606.1/PMC10933606.1.xml"""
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
    m,c,x,P,Q,I,L,a,b,r,x0,Z=s.symbols('m c x P Q I L a b r x0 Z',positive=True)
    M=-a*m+b*c*x/(r*x0)
    C=a*m*r*x0/x-b*c
    X=P*(1-I*c/(L+c))-Q*x
    def dt(h):return h.diff(m)*M+h.diff(c)*C+h.diff(x)*X
    check("moving volume balance",s.cancel(dt(r*x0*m+x*c)-c*X)==0)
    check("dilution correction",s.cancel(r*x0*M+x*(C-c*X/x)+X*c)==0)
    at=lambda h:h.subs({m:Z,c:0,x:x0})
    w=P-Q*x0
    j=P*I*a*r/L
    check("second derivative",s.cancel(at(dt(X))+Q*w+j*Z)==0)
    check("third derivative",s.cancel(at(dt(dt(X)))-Q**2*w-j*Z*(a+b+w/x0+Q)-2*j*a*r*Z**2/L)==0)
    check("absorption recovered",s.cancel((2*j*a*r/L)*L/(2*j*r)-a)==0)
    return names


def main():
    payload = dict(problem_id="vitro-pk-pd-modeling-101111cts13714", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
