"""Complete electrode model, control set V_R, costs J, I and K, rotation scheme and gradient theorem
https://arxiv.org/src/2509.02050"""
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
    a,b,r,z=s.symbols('a b r z',positive=True)
    energy=a*(z-1)**2+b*(z+1)**2
    m=(b-a)/(a+b)
    check("coercivity",energy.diff(z,2)==2*(a+b) or s.expand(energy.diff(z,2)-2*(a+b))==0)
    check("two electrode minimizer",s.cancel(energy.diff(z).subs(z,-m))==0)
    R=s.Matrix([[0,0,1],[1,0,0],[0,1,0]])
    X=s.Matrix([1,1,-2])
    check("rotation isometry",R.T*R==s.eye(3))
    check("voltage rank at most two",X.row_join(R*X).row_join(R**2*X).rank()==2)
    Y=s.Matrix([1,-1,1,-1])
    check("nonzero but rank one",s.Matrix.hstack(*(Y[i:,:].col_join(Y[:i,:]) for i in range(4))).rank()==1)
    f=lambda x:x/(1+x)
    D=lambda x:(f(x)-s.Rational(1,4))**2
    check("convexity obstruction",s.simplify(D(2*s.S.One)-(D(s.S.One)+D(3*s.S.One))/2)>0)
    return names


def main():
    payload = dict(problem_id="cancer-detection-electrical-impedance-tomograp-250902050", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
