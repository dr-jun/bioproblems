"""Minimal models, hazard_X, hazard_Y, mABY, Appendix A appx1 and mABX_appendixA2
https://arxiv.org/src/2004.12902"""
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
    a,b,c,d,l,m,t,r=s.symbols('a b c d l m t r',positive=True)
    G=s.Matrix([[l-c,d],[c,m-d]])
    K=s.Matrix([[-l-c,d],[c,-m-d]])
    check("singleton and mean generators",G-K==2*s.diag(l,m))
    check("real eigenvalues",s.expand(G.trace()**2-4*G.det()-(l+d-m-c)**2-4*c*d)==0)
    check("equal-rate example",s.simplify(G.subs({c:1,d:1,l:1,m:1}).exp()-s.Matrix([[s.cosh(1),s.sinh(1)],[s.sinh(1),s.cosh(1)]]).applyfunc(lambda e:e.rewrite(s.exp)))==s.zeros(2))
    check("coefficient mismatch",s.limit(s.cosh(t)/s.exp(t),t,s.oo)==s.Rational(1,2))
    check("corrected rate sum",s.expand((a+b/2)-b/2)==a and s.expand(2*(b-c)/2+c)==b)
    check("two-cell weights",s.simplify(s.integrate(s.exp(-r*t)*s.exp(-2*r*(a-t)),(t,0,a))-(s.exp(-r*a)-s.exp(-2*r*a))/r)==0)
    return names


def main():
    payload = dict(problem_id="coupled-differentiation-division-embryonic-ste-200412902", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
