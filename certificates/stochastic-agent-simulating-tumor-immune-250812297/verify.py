"""C_dea_targeted, Targeted_beta, eqB, treatment strengths and Figs. 11–13
https://arxiv.org/src/2508.12297"""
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
    x,e,h,n=s.symbols('x eta h n',positive=True)
    a=e*x
    b=e*(1-x)
    m=a/(a+b)
    m2=a*(a+1)/((a+b)*(a+b+1))
    check("beta conditional mean",s.cancel(m-x)==0)
    check("beta conditional variance",s.cancel(m2-m*m-x*(1-x)/(1+e))==0)
    check("heterozygosity decay",s.cancel(m-m2-e*x*(1-x)/(1+e))==0)
    check("invalid endpoint shapes",a.subs(x,0)==b.subs(x,1)==0)
    f=h**n/(h**n+x**n)
    check("endpoint response",f.subs(x,0)==1 and f.subs(x,1)==h**n/(1+h**n))
    check("monotone response",s.simplify(s.diff(f,x)+n*h**n*x**(n-1)/(h**n+x**n)**2)==0)
    return names


def main():
    payload = dict(problem_id="stochastic-agent-simulating-tumor-immune-250812297", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
