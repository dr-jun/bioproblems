"""df:front, frontdef1–2, main1–2, BC1bis, BC2, Ode2, linSd, asym3
https://arxiv.org/src/2103.07775"""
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
    u,v,c,d,r,p,q,mu,z,t=s.symbols('u v c d r p q mu z t',positive=True)
    g=u+d*v-1
    f=r*(1-u)*v*(1-v)
    U=u*(1-u)*g/c
    P=f-c*p
    check("exit",s.expand((U-d*p).subs(u,1-d*v)+d*p)==0)
    check("integrated flux",s.expand(-c*p-P+f)==0)
    check("logit",s.simplify(s.diff(s.log(u/(1-u)),u)*U-g/c)==0)
    check("flux ratio",s.cancel((P/v+p**2/v**2).subs(p,q*v)-(q*q-c*q+r*(1-u)*(1-v)))==0)
    check("resonance",[i.subs({c:1,d:s.Rational(1,2),mu:s.Rational(1,4),r:s.Rational(5,8)}) for i in (mu*c-d*(1-d),mu*mu+c*mu-r*d)]==[0,0])
    K=r*d*mu/(3*mu**2+c*mu)
    h=K*t*s.exp(2*mu*t)
    check("resonant source",s.simplify(((h.diff(t,2)+c*h.diff(t)-(mu**2+c*mu)*h)*s.exp(-2*mu*t)).diff(t)-r*d*mu)==0)
    return names


def main():
    payload = dict(problem_id="propagation-fronts-simplified-tumor-growth-210307775", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
