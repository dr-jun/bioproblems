"""Metastatic cell transition ODE, five-equation cusp test, Fig. 9 and Appendix B
https://arxiv.org/src/2203.15888"""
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
    x,r,k=s.symbols('x r k')
    P=((1+200*x)*(1+32*r**5*(1+x)**5)*((1-50*x)*x**3+50*(20-x)*k**3)-10000000*x*(k**3+x**3)).expand()
    F=s.Matrix([P,P.diff(x),P.diff(x,2)])
    J=F.jacobian([x,r,k])
    C=[s.Rational(q,10**15) for q in [43501045476190,1028071456932951,134352688793418]]
    eps=s.Rational(1,10**12)
    mid=dict(zip([x,r,k],C))
    def bound(poly):
        w=s.Poly(poly,x,r,k)
        lo=hi=0
        for powers,b in w.terms():
            a=s.prod((v-eps)**i for v,i in zip(C,powers))
            z=s.prod((v+eps)**i for v,i in zip(C,powers))
            lo+=min(b*a,b*z)
            hi+=max(b*a,b*z)
        return lo,hi
    M=J.subs(mid).inv()
    q=(M*F.subs(mid))
    E=s.eye(3)-M*J
    check("Newton self map displacement",max(abs(i) for i in q)<eps/4)
    check("uniform infinity contraction",max(sum(max(map(abs,bound(E[i,j]))) for j in range(3)) for i in range(3))<s.Rational(1,2))
    check("negative cubic and transverse orientation",bound(J[2,0])[1]<0 and bound(J[0,1])[0]>0 and bound(J[0,1]*J[1,2]-J[0,2]*J[1,1])[0]>0)
    check("exact slope strictly between -0.15423 and -0.15422",bound(100000*J[0,2]-15422*J[0,1])[0]>0 and bound(100000*J[0,2]-15423*J[0,1])[1]<0)
    check("Descartes sign sequence",all(bound(sign*coeff)[0]>0 for coeff,sign in zip(s.Poly(P,x).all_coeffs(),[-1]*7+[1,1,-1,1])))
    check("elimination",s.cancel(P/(50*(k**3+x**3)*(1+200*x)*(1+32*r**5*(1+x)**5))-
        (s.Rational(1,50)+s.Rational(999,50)*k**3/(k**3+x**3)-x-200000*x/((1+200*x)*(1+32*r**5*(1+x)**5))))==0)
    return names


def main():
    payload = dict(problem_id="cusp-bifurcation-metastatic-breast-cancer-220315888", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
