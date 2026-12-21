"""Traveling-wave scenario, derivation_of_boundary, gamma_threshold_traveling, nonlinear_functional_map, thm:traveling_wave_bifurcation
https://arxiv.org/src/2608.30796"""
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
    a,e,u,b,z=s.symbols("a e u b z", positive=True)
    q=a+e
    d=e*(e+2*a)
    H=(a*u-d)*(u*u+2*q*u+d)/(u*(u*u+2*a*u-d))
    P=u**4+4*(e+2*a)*u**3+(2*e+4*a)*(2*e+5*a)*u**2+4*a*(e+2*a)**2*u-e*(e+2*a)**3
    check("simple crossing derivative",s.cancel(H.diff(u)-e**2*P/(u**2*(u*u+2*a*u-d)**2))==0)
    k=(u+d/u)/2
    beta=(u-d/u)/2
    S=s.sqrt(1+d)
    E=(1-k/(a+beta))/(a+1)-a/((k+q)*(q+S))
    check("transversality factor",s.cancel(E-2*u*(H-a*(a+1)/(q+S))/((a+1)*(u*u+2*q*u+d)))==0)
    w=s.Symbol('w')
    check("strict log concavity numerator",s.expand((1+w)**4-4*w*w*((1-w)**2+4)-(1-w)**2*(-3*w*w+6*w+1))==0)
    R=s.sqrt(2)
    G=s.sqrt(1+b**2)
    C=s.Rational(1,2)
    B=-1/(2*R)
    v=C/(1+b)
    E1=C-G*v+B/(G+R)
    check("threshold bracket",E1.subs(b,0)<0 and E1.subs(b,1)>0)
    m,n=s.symbols('m n')
    tr=s.solve([m-n+R*B+C/2,m+n],(m,n))
    check("transmission second order means",tr=={m:s.Rational(1,8),n:-s.Rational(1,8)})
    F=b*C/4+tr[m]/(b+1)-(G**2*v-B)/2+(b*b*v+C)/4
    check("unprojected mean at threshold",s.simplify(F-b/(4*(1+b))+1/(4*R))==0)
    check("speed correction for the graph",s.simplify(F+v/2-(1-1/R)/4)==0)
    return names


def main():
    payload = dict(problem_id="tumor-boundary-instability-induced-pressure-260830796", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
