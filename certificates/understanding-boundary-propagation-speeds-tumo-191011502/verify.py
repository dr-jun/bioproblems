"""arXiv 1910.11502, analytical solutions, three-zone ansatz, rel:2d3, rel:3d3, frel1, frel3
https://arxiv.org/src/1910.11502"""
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
    q,r,h,T,z,t=s.symbols('q r h T z t',positive=True)
    for k in [1,2]:
        def series(expr):
            return s.expand(s.series(expr,z,0,3).removeO())
        def A(n,j):
            return s.prod((4*n**2-(2*i-1)**2)/(8*i) for i in range(1,j+1))
        def B(n,sign):
            return sum(A(n,j)*(sign*q*z)**j for j in range(3))
        n=s.Rational(k-1,2)
        inner=series(q*B(n+1,-1)/B(n,-1))
        outer=series(q*B(n,1)/B(n+1,1))
        check('interior Bessel '+str(k),s.expand(inner-q+k*q*q*z/2-k*(k-2)*q**3*z**2/8)==0)
        V=series((inner+sum(s.binomial(k,i)*t**(i+1)*z**i/(i+1) for i in range(k+1)))/(1+t*z)**k)
        check('shell speed '+str(k),s.expand(V.coeff(z,1)+k*(t+q)**2/2)==0)
        W=series(outer.subs(z,z/(1+z*h)))
        F=series(q*q+s.integrate(V,(t,0,h))+W*V.subs(t,h)-T*T/2)
        b=k*(T**3-2*q**3)/(6*T)
        val=s.expand(F.subs(h,T-2*q+b*z))
        check('interface '+str(k),s.cancel(val.coeff(z,0))==0 and s.cancel(val.coeff(z,1))==0)
        e=s.expand(V.subs(t,T-2*q+b*z)).coeff(z,1)
        check('leading speed '+str(k),s.cancel(e+k*(T-2*q)*(2*T*T-2*T*q-q*q)/(6*T))==0)
        crit=k*q*q*z/2+3*k*k*q**3*z**2/16
        check('critical matching '+str(k),series(F.subs({h:crit,T:2*q}))==0)
        check('critical speed '+str(k),series(V.subs(t,crit)-q+k*(3*k+4)*q**3*z*z/16)==0)
    check('one dimensional root',s.expand((h+q*t+q)**2-(T*T-q*q*(1-t*t))-(h*h+2*q*(1+t)*h+2*q*q*(1+t)-T*T))==0)
    return names


def main():
    payload = dict(problem_id="understanding-boundary-propagation-speeds-tumo-191011502", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
