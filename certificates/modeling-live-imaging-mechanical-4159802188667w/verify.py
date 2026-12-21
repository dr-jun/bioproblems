"""Continuous model of the dorsal aorta, Eqs. (8)–(24), experimental comparison
https://pmc-oa-opendata.s3.amazonaws.com/PMC8085226.1/PMC8085226.1.xml"""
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
    a,b,p,n,k,z,C=s.symbols('a b p n k z C',positive=True)
    m=n*n
    D=(a+b*m**2+p*(m-1)+C)*(a+b)*m-m*(a+b*m)**2
    check("exact transverse determinant",s.expand(D-m*((m-1)*(a*b*(m-1)+p*(a+b))+C*(a+b)))==0)
    check("no foundation first mode",s.simplify((a*b*(m-1)/(a+b)).subs(n,2)-3*a*b/(a+b))==0)
    check("transverse pressure interval",s.factor(D.subs({a:3,b:1,n:2,p:-s.Rational(5,2),C:0}))==-12)
    L,M=s.symbols('lam mu',positive=True)
    A=L+2*M
    S=A-p-(L-p)**2/A
    check("axisymmetric stiffness",s.simplify(S-(4*M*(L+M)-p*(p-L+2*M))/A)==0)
    Y=s.symbols('Y',positive=True)
    check("optimum wavenumber",s.simplify((b*Y+S/Y).diff(Y)-(b*Y**2-S)/Y**2)==0)
    check("adjacent mode comparison",s.cancel((b*z+C/z)-(b*k+C/k)-(z-k)*(b-C/(k*z)))==0)
    return names


def main():
    payload = dict(problem_id="modeling-live-imaging-mechanical-4159802188667w", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
