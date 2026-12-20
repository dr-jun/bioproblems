"""PMC8548820, equations (1)–(5), Type2 threshold
https://pmc-oa-opendata.s3.amazonaws.com/PMC8548820.1/PMC8548820.1.xml"""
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
    n,h,r,d=s.symbols('n h r d',positive=True)
    L=s.log(h/n)
    check('deterministic crossing',s.simplify(n*s.exp((r-d)*L/(r-d))-h)==0)
    check('printed nonunit rate',s.simplify((n*s.exp(2*2*L)).subs({n:2000,h:10**9}))!=10**9)
    for N in range(2,8):
        for x,y in [(2,1),(1,1),(1,3)]:
            z=s.Rational(y,x)
            v=[s.Rational(i,N) if x==y else (1-z**i)/(1-z**N) for i in range(N+1)]
            check('absorption '+str((N,x,y)),v[0]==0 and v[N]==1 and all(x*(v[i+1]-v[i])+y*(v[i-1]-v[i])==0 for i in range(1,N)))
    return names


def main():
    payload = dict(problem_id="mathematical-locoregional-recurrence-caused-fonc2021743328", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
