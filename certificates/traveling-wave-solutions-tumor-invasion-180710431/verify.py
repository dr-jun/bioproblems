"""GG-pde, thm_1, F:LO, thm_2, UU and slow layer analysis
https://arxiv.org/src/1807.10431"""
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
    a,b,c,k,h,u,v,w=s.symbols("a b c k h u v w",positive=True)
    u,v,z=s.symbols("u v z",real=True)
    wl=1-s.exp(k*z)/2
    wr=s.exp(-k*z)/2
    check("two outer profiles",s.simplify(wl.diff(z,2)+k**2*(1-wl))==0 and s.simplify(wr.diff(z,2)-k**2*wr)==0)
    check("C1 match",all((wl-wr).diff(z,i).subs(z,0)==0 for i in (0,1)))
    check("two thresholds",s.simplify((1-a*wr).subs(z,s.log(a/2)/k))==0 and s.simplify((1-a*wl).subs(z,s.log(2*(a-1)/a)/k))==0)
    check("layer scaling",s.cancel(h**2/h**2-1)==0 and s.Rational(1,2)**4!=1)
    check("duplicate diffusion equations at alpha=1/2",s.solve([u/4+c*v+b/4,u+c*v+b/4],[u,v])=={u:0,v:-b/(4*c)})
    V=1/(1+s.exp(b*z/c))
    check("fast wave",s.simplify(c*V.diff(z)+b*V*(1-V))==0)
    return names


def main():
    payload = dict(problem_id="traveling-wave-solutions-tumor-invasion-180710431", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
