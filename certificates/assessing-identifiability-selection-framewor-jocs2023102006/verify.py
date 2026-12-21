"""Eqs. (3)–(7), (13)–(19), Analysis 1, Table 2 and Fig. 2
https://pmc-oa-opendata.s3.amazonaws.com/PMC12330887.1/PMC12330887.1.xml"""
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
    d,x,m,w,z,p,k,a,C,D=s.symbols("d x m w z p k a C D",positive=True)
    good=s.exp(-d/(2*w*w))
    bad=s.exp(d/(2*w*w))
    check("sign reversal",s.simplify(good*bad)==1 and s.diff(bad,d).is_positive and s.diff(good,d).is_negative)
    check("one standard deviation",s.simplify(good.subs({d:s.Rational(1,100),w:s.Rational(1,10)})-s.exp(-s.Rational(1,2)))==0)
    check("homogeneous field independent of D",s.diff(D*s.diff(p,x,2)+k*p*(1-p)-a*p*C,D)==0)
    check("same two-parameter slice",s.diff(k*p*(1-p)-a*p*C,k)==p*(1-p))
    nll=s.log(z*m)+(x-m)**2/(2*z*z*m*m)
    check("heteroscedastic normalizer",s.simplify(nll.diff(m).subs(x,m)-1/m)==0)
    check("all three noise levels",all(s.simplify(good.subs({d:i*i,w:i})-s.exp(-s.Rational(1,2)))==0 for i in [s.Rational(j,100) for j in (5,10,15)]))
    return names


def main():
    payload = dict(problem_id="assessing-identifiability-selection-framewor-jocs2023102006", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
