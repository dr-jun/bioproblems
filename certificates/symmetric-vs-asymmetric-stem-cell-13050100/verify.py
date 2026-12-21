"""Tunneling rates, rate, Y1–Y2, stem_no, eq:opt1, eq:opt, P2new and eqy1
https://arxiv.org/src/1305.0100"""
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
    a,z,y,r,w,L,sig,u=s.symbols('a z y r w L sig u',positive=True)
    ta=r*a*y**2+L*(1-y)-r*y
    G=a*(z*y+sig*(z-y)**2/2)-z
    check("split",s.expand(G-a*(sig*(z*z+y*y)/2+(1-sig)*z*y)+z)==0)
    check("saturation",G.subs(z,0)==a*sig*y**2/2)
    check("complement is not the root", [ta.subs({a:s.Rational(3,4),r:3,L:3,y:t}) for t in [s.Rational(2,3),s.Rational(1,3)]]==[0,s.Rational(5,4)])
    Y=2*w/(a*(1+w*w))
    Z=w*Y
    lam=r*Y*(1-a*Y)/(1-Y)
    check("symmetric parametrization",s.cancel(ta.subs({y:Y,L:lam}))==0 and s.cancel(G.subs({z:Z,y:Y,sig:1}))==0)
    rate=(1-1/lam)*(1-Z)+(1+1/lam)*(1-Y)
    alt=2-2*w*(1+w)/(a*(1+w*w))-(a*(1-w)-2*(1-a)*w/(1-w))/(a*r)
    check("eliminate the pool fraction",s.cancel(rate-alt)==0)
    poly=(a*(1-w)**2+2*(1-a))*(1+w*w)**2-2*r*(1+2*w-w*w)*(1-w)**2
    check("stationary polynomial",s.cancel(alt.diff(w)*a*r*(1-w)**2*(1+w*w)**2-poly)==0)
    check("near-neutral slope counterexample",s.limit(poly.subs({a:1-u**3,r:1-u**3,w:1-u/2})/u**3,u,0)>0)
    return names


def main():
    payload = dict(problem_id="symmetric-vs-asymmetric-stem-cell-13050100", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
