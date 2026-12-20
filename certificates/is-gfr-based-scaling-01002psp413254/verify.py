"""PMC11706418, (1)–(4), Fig. 1 and S2
https://pmc-oa-opendata.s3.amazonaws.com/PMC11706418.1/PMC11706418.1.xml"""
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
    a,c,f,g,F,G=s.symbols('ra rc fa fc Ga Gc',positive=True)
    m=s.symbols('model',positive=True)
    ratio=(m/F*f*F*(1-a))/(g*G*(1-c))
    check('factorization',s.cancel(ratio-m/G*f/g*(1-a)/(1-c))==0)
    check('reabsorption sensitivity',s.simplify(s.diff(ratio,c)-ratio/(1-c))==0)
    for j in [s.Rational(1,2),1,2]:
        check('inclusive boundary '+str(j),s.simplify(ratio.subs(c,1-m*f*(1-a)/(j*g*G))-j)==0)
    check('adult 70 percent alone insufficient',ratio.subs({a:s.Rational(7,10),c:s.Rational(9,10),g:1,f:1,m:G})==3)
    return names


def main():
    payload = dict(problem_id="is-gfr-based-scaling-01002psp413254", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
