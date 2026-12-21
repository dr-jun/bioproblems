"""Methods (1)–(5), 13 antipodal pairs, Fig. 3 and Figs. S3–S4
https://pmc-oa-opendata.s3.amazonaws.com/PMC4597369.1/PMC4597369.1.xml"""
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
    r,t,u,q,h,k,b,K=s.symbols('r t u q h k b K',positive=True)
    L=r*r*q+t*t*(1-q)
    check("rotation sign",s.expand(q*L-r*r*q-q*(1-q)*(t-r)*(t+r))==0)
    check("axial exception",L.subs(q,1)==r*r and L.subs(q,0)==t*t)
    check("stretch threshold",s.cancel(L.subs(q,(t*t-1)/(t*t-r*r))-1)==0)
    check("continuous isotropic average",s.integrate(L.subs(q,u*u),(u,0,1))==(r*r+2*t*t).expand()/3)
    I=(r*r+2*t*t)/(r*t*t)**s.Rational(2,3)
    W=h*(I-3)/2+K*(r*t*t-1)**2/2+k*(s.exp(b*(I-3)**2/9)-1)/(2*b)
    check("principal stress difference",s.simplify(r*W.diff(r)-t*W.diff(t)/2-(r*r-t*t)/(r*t*t)**s.Rational(2,3)*(h+2*k*(I-3)*s.exp(b*(I-3)**2/9)/9))==0)
    return names


def main():
    payload = dict(problem_id="remodeling-extracellular-matrix-due-solid-20720151047929", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
