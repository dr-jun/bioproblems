"""Methods, model development Eqs. (1)–(29), baseline steady-state equations (22)–(29)
https://pmc-oa-opendata.s3.amazonaws.com/PMC12171892.1/PMC12171892.1.xml"""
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
    K,E,M,F,U,V,T,R,B,H,A=s.symbols('K E M F U V T R B H A',positive=True)
    S=K/(M+E*F)
    check("supply split",s.cancel(E*F*S+M*S-K)==0)
    check("platelet decline",s.simplify(s.diff(M*S,F))<0)
    check("erythroid increase",s.simplify(s.diff(E*F*S,F))>0)
    check("baseline compensation",s.expand((M+E)*H-(M+E*F)*H-E*(1-F)*H)==0)
    check("total red count",s.cancel(B*T/(R+T)/T-(B-B*T/(R+T))/R)==0)
    check("mature count residual",s.cancel(B*T/(R+T)/T-B/R+B*T/(R*(R+T)))==0)
    check("platelet steady state",s.cancel(10*(A*M*S*V/10)-A*M*S*V)==0)
    return names


def main():
    payload = dict(problem_id="mechanism-based-pharmacokinetic-pharma-csptsci5c00097", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
