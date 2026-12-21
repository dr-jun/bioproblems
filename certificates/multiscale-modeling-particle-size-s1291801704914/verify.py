"""Stokeslets (1)–(4), Brownian motion (5), cell-free comparison (6)–(7), Figs. 5, 8–10
https://pmc-oa-opendata.s3.amazonaws.com/PMC5702122.1/PMC5702122.1.xml"""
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
    x,y,e,d,t,v=s.symbols('x y e d t v',positive=True)
    R=x*x+y*y+e*e
    u=-(s.log(R)-2*e**2/R)/8+x*x/(4*R)
    w=x*y/(4*R)
    P=x*(R+e**2)/(2*R**2)
    check("incompressibility",s.cancel(u.diff(x)+w.diff(y))==0)
    check("regularized x force",s.cancel(u.diff(x,2)+u.diff(y,2)-P.diff(x)+2*e**4/R**3)==0)
    check("transverse balance",s.cancel(w.diff(x,2)+w.diff(y,2)-P.diff(y))==0)
    G=s.exp(-(x-v*t)**2/(4*d*t))/s.sqrt(s.pi*d*t)
    check("corrected drift derivative",s.simplify(G.diff(t)+v*G.diff(x)-d*G.diff(x,2))==0)
    check("Eq 7 moved peak residual",s.simplify((((1+v)*G.diff(t)-d*G.diff(x,2))/G).subs(x,v*t)+v/(2*t))==0)
    H=G/2-v/(2*d)*s.exp(v*x/d)*s.erfc((x+v*t)/s.sqrt(4*d*t))
    H+=G/2
    check("reflected drift heat equation",s.simplify(H.diff(t)+v*H.diff(x)-d*H.diff(x,2))==0)
    check("zero flux boundary",s.simplify((v*H-d*H.diff(x)).subs(x,0))==0)
    return names


def main():
    payload = dict(problem_id="multiscale-modeling-particle-size-s1291801704914", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
