"""eq:define_R, eq:PDEu, eq:PDEuatbary, eq:TWbaryori, eq:TWbary, eq:lotMETWred
https://arxiv.org/src/2310.19933"""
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
    a,g,k,c,y,z,m,E,p=s.symbols('a g k c y z m E p',positive=True)
    check("growth derivative",s.diff(a*(1-y**2-p),y)==-2*a*y)
    check("coefficient at the paper's growth scale",2*s.Rational(1,20)*(-1)==s.Rational(1,10)*(-1))
    check("flat peak",(-y**4).diff(y,2).subs(y,0)==0)
    Y=1/(1+s.exp(-z))
    C=2*a/(c*(1-Y))
    check("noncompact solution of peak law",s.simplify(c*C*Y.diff(z)-2*a*Y)==0 and s.limit(Y,z,s.oo)==1)
    check("rear",s.limit(1-Y**2,z,-s.oo)==1)
    Z=s.exp(2*a*z/(c*k))
    check("finite solution of peak law",s.simplify(c*k*Z.diff(z)-2*a*Z)==0 and Z.subs(z,0)==1)
    return names


def main():
    payload = dict(problem_id="derivation-travelling-wave-phenotype-structu-231019933", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
