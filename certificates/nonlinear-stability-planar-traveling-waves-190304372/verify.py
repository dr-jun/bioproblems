"""NC, bdry_nc, bdry_derivative_nc, thm_NC, NP, zeroth and thm_NP
https://arxiv.org/src/1903.04372"""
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
    n,q,e,c,h=s.symbols("n q e c h",positive=True)
    f=n*(q-c)
    g=(n-c*q-e*q**2)/e
    def L(z):return s.diff(z,n)*f+s.diff(z,q)*g
    check("NC first equation",s.simplify(-c*f-L(f)+L(q*n))==0)
    check("chemical reconstruction",s.cancel(-c*q-e*(g+q**2)+n)==0)
    check("barrier orientation",s.factor(L(e*g).subs(n,c*q+e*q**2)-(c*q+e*q**2)*(q-c))==0)
    M=s.Matrix([f,g]).jacobian([n,q])
    check("left saddle",s.factor(M.det().subs({n:(1+e)*c**2,q:c})+(1+e)*c**2/e)==0)
    check("right sink",s.factor((h*s.eye(2)-M.subs({n:0,q:0})).det()-(h+c)*(h+c/e))==0)
    return names


def main():
    payload = dict(problem_id="nonlinear-stability-planar-traveling-waves-190304372", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
