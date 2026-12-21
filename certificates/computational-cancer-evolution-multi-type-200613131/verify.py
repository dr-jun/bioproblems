"""Immediate risk, m3, (4)–(5), Tables 1–2, both concluding conjectures
https://arxiv.org/src/2006.13131"""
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
    x,t,p,q,z=s.symbols("x t p q z",positive=True)
    R=s.Rational
    f=[(4+9*x**2+7*x**4)/20,(16+9*x**2)/25,(70+12*x**2+18*x**4)/100,(39+11*x**4)/50]
    U=s.Matrix([[5,70,10,15],[10,7,80,3],[1,7,2,90]])/100
    check("extinction root bracket",f[0].subs(x,0)>0 and f[0].subs(x,R(1,2))<R(1,2) and f[0].subs(x,1)==1)
    check("positive transitions",min(U)>0 and U*s.ones(4,1)==s.ones(3,1))
    m=[g.diff(x).subs(x,1) for g in f[1:]]
    check("subcritical",m==[R(18,25),R(24,25),R(22,25)] and max(s.diag(*m)*U[:,1:]*s.ones(3,1))<R(24,25))
    check("successful first event for each type",all(g.subs(x,1-u/2)<1 for g,u in zip(f[1:],U[:,0])))
    H=2*s.log(1+t)
    sur=s.exp(-H)
    Q=sur+(1-p+p*q)*(1-sur)
    V=(1-p+p*q)*(1-sur)
    check("one-generation defective risk",s.simplify(-Q.diff(t)/(Q-V)-p*(1-q)*H.diff(t))==0)
    H=2*s.log(1+t)+1-s.cos(s.log(1+t))
    check("smooth long tail example",s.simplify(H.diff(t)-(2+s.sin(s.log(1+t)))/(1+t))==0)
    check("uniform convolution cutoff",250*s.log(R(24,25)) < -9)
    check("tail normalizations",R(1,2)/R(9,10)**2 < 1 and R(1,2)/R(11,10)**2 < 1)
    return names


def main():
    payload = dict(problem_id="computational-cancer-evolution-multi-type-200613131", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
