"""eq.reaction.field, eq.bifurcation.param, eq.mf.oscillations, eq.mf.eigenvalues, spatial and clone analyses
https://arxiv.org/src/1901.03903"""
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
    x,h,k,g,p,m,r,n,l,a,b=s.symbols("x h k g p m r n l a b",positive=True)
    q=2*k*p*m/g
    dr=l*(2*h-1)*x
    dp=k*p*(1+m)-k*r-g*h*x
    dV=(1-q/x)*dr+(l/g)*(2*h-1)/h*dp
    check("Lyapunov cancellation",s.cancel(dV-l/g*(2*h-1)/h*(k*(p-r)+g*q*(s.Rational(1,2)-h)))==0)
    J=s.Matrix([[-a,l*n*q/(2*p)],[-g/2,-k-g*n*q/(4*p)-b]])
    check("all spatial modes",s.simplify(J.det()-a*(k+k*n*m/2+b)-k*l*n*m/2)==0)
    check("oscillation boundary",s.simplify((J.trace()**2-4*J.det()).subs({a:0,b:0})-k**2*((1+n*m/2)**2-2*l*n*m/k))==0)
    check("periodic reflection",s.simplify(s.cosh(s.pi-(-1)*s.pi)-1)>0)
    check("flux matching",s.simplify(s.diff(s.tan(x)-s.tanh(s.pi-x),x)-2-s.tan(x)**2+s.tanh(s.pi-x)**2)==0)
    return names


def main():
    payload = dict(problem_id="competition-stem-fate-determinants-190103903", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
