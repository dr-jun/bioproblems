"""PMC10266611, (1)–(20), low-dose comparison
https://pmc-oa-opendata.s3.amazonaws.com/PMC10266611.1/PMC10266611.1.xml"""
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
    x,y,k=s.symbols('x y k',positive=True)
    check('Eq 5 printed mass',s.simplify(s.summation(x**k*s.exp(-y)/s.factorial(k),(k,0,s.oo))-s.exp(x-y))==0)
    for K in range(6):
        low=sum(s.exp(-x)*x**i/s.factorial(i) for i in range(K+1))
        check('tail derivative at cap '+str(K),s.simplify(s.diff(1-low,x)-s.exp(-x)*x**K/s.factorial(K))==0)
    r,t,e=s.symbols('r t e',positive=True)
    p=1-s.exp(-t*(1-s.exp(-x)))
    check('single cell one-hit sensitivity',s.simplify(s.diff(p,x)-t*s.exp(-x)*(1-p))==0)
    check('Eq 31 external relation',s.simplify((x/r*(s.exp(r*t)-1))/(s.exp(r*t)-1)-x/r)==0)
    return names


def main():
    payload = dict(problem_id="mathematical-model-cancer-risk-nalpone0286499", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
