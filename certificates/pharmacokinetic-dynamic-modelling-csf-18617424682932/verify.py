"""PMC3507764, (3)–(9), Fig. 3 and Discussion
https://pmc-oa-opendata.s3.amazonaws.com/PMC3507764.1/PMC3507764.1.xml"""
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
    D,K,k,V=s.symbols('D K k V',positive=True)
    A=D-V/k*s.log(1+k*D/(k*K+V))
    check('recovery derivative',s.simplify(s.diff(A,D)-k*(K+D)/(k*(K+D)+V))==0)
    check('convexity',s.simplify(s.diff(A,D,2)-k*V/(k*(K+D)+V)**2)==0)
    check('zero limit',s.simplify(s.limit(A/D,D,0)-k*K/(k*K+V))==0)
    check('infinite limit',s.limit(A/D,D,s.oo)==1)
    check('split loss',bool((A-2*A.subs(D,D/2)).subs({k:1,V:1,K:1,D:2}).evalf(40)>0))
    check('no loss',A.subs(V,0)==D)
    return names


def main():
    payload = dict(problem_id="pharmacokinetic-dynamic-modelling-csf-18617424682932", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
