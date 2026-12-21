"""arXiv 1508.00437, Linear Stability Analysis, shapeperturbation:ODE, K1computed, criticalA:specificchoice and signXY
https://arxiv.org/src/1508.00437"""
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
    q,C,l,P,D,a,b,f,X,w=s.symbols('q C l P D a b f X w',positive=True)
    for d in [2,3]:
        m=l+d-2
        B=l*a-(l+m*D)*P
        base=(l*a-(l+d*D)*P)/(D*q)
        mode=l*b/d+w*C*(base-X*B)
        neutral=d*w*C*(((1+s.Integer(d)*D/l)*P-a)/(D*q)+X*(a-(1+m*D/l)*P))
        check('neutral threshold d='+str(d),s.cancel(mode.subs(b,neutral))==0)
        cut=neutral.subs({l:2,D:1,P:s.Rational(1,10)})
        check('slope d='+str(d),s.cancel(cut-d*w*C*(1/q-X)*(s.Rational(d+2,20)-a))==0)
        if d==3:
            printed=neutral+6*w*C*X*D*P/l
            check('3D published residual',s.cancel(mode.subs(b,printed)-2*w*C*X*D*P)==0)
            check('claimed direction is reversed',cut.subs({q:1,X:s.Rational(3,4),a:s.Rational(3,10),w:1,C:1})<0)
    for n in [s.Integer(1),s.Rational(3,2)]:
        for arg in [s.Rational(1,100),1,13]:
            def I(j):return s.besseli(j,arg).evalf(40)
            check('Bessel ratio '+str((n,arg)),0<I(n-1)*I(n+1)/I(n)**2<1)
    return names


def main():
    payload = dict(problem_id="cahn-hilliard-darcy-tumour-growth-150800437", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
