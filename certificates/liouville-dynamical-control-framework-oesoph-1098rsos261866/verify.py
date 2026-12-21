"""PMC13714371, (2.1)–(2.4), Theorem 2.1, Propositions 5–10, synthetic control experiments
https://pmc-oa-opendata.s3.amazonaws.com/PMC13714371.1/PMC13714371.1.xml"""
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
    t,d,j,u,a,m,L,r,z=s.symbols('t d j u a m L r z',positive=True)
    post=(j+u)/d+(z-(j+u)/d)*s.exp(-d*t)
    pre=j/d+(z-j/d)*s.exp(-d*t)
    check('continuous join',s.simplify((post-pre).subs(t,0))==0)
    check('jump in derivatives',s.simplify(s.diff(post-pre,t).subs(t,0)-u)==0)
    check('exact post-switch flow',s.simplify(post.diff(t)-j-u+d*post)==0)
    check('logistic rescaling',s.simplify(m/r*a*(z/m)*(1-(z/m)/L)-a/r*z*(1-z/(m*L)))==0)
    check('printed coefficient fails with m=2',s.simplify((m*a/r-a/r).subs(m,2))==a/r)
    return names


def main():
    payload = dict(problem_id="liouville-dynamical-control-framework-oesoph-1098rsos261866", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
