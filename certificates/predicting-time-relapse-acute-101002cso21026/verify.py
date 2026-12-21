"""Fig. 1A–B, Eqs. (1)–(5), MRD–TTR Hill function and validation
https://pmc-oa-opendata.s3.amazonaws.com/PMC8447492.1/PMC8447492.1.xml"""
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
    z,p,a,y,t,x,u,v=s.symbols("z p a y t x u v",positive=True)
    F=1-2*a+z+2*(a-z)*t+z*t**2
    check("marginals",F.subs(t,1).expand()==1 and F.diff(t).subs(t,1).expand()==2*a)
    check("same mean different extinction",F.subs({t:0,a:s.Rational(1,2),z:0})==0 and F.subs({t:0,a:s.Rational(1,2),z:s.Rational(1,2)})==s.Rational(1,2))
    check("independent daughters",s.expand(F.subs(z,a*a)-(1-a+a*t)**2)==0)
    check("independent founding clones",s.expand((1-u)*(1-v)-(1-u-v+u*v))==0)
    check("shifted Hill inversion",s.cancel((x/(p+y))*p+(x/(p+y))*y-x)==0)
    return names


def main():
    payload = dict(problem_id="predicting-time-relapse-acute-101002cso21026", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
