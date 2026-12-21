"""arXiv 2303.15828, (P), §2 stationary problem ps and theorem th1 (2)(iii)
https://arxiv.org/src/2303.15828"""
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
    r,x,E,L,m,h=s.symbols('r x e l m h',positive=True)
    inner=m+L*E*(r**2-x**2)/6
    outer=m+L*(r**2-x**2)/6+L*(E-1)*x**2*(1-x/r)/3
    for f,j,name in [(inner,L*E,'core'),(outer,L,'shell')]:
        check(name+' radial equation',s.simplify(s.diff(r**2*s.diff(f,r),r)-j*r**2)==0)
        check(name+' threshold',f.subs(r,x)==m)
    check('flux continuity',s.simplify(s.diff(outer-inner,r).subs(r,x))==0)
    check('regular centre',s.diff(inner,r).subs(r,0)==0)
    D=1+(2*E-3)*x**2-2*(E-1)*x**3
    check('outer boundary',s.simplify(6*(outer.subs(r,1)-m)-L*D)==0)
    check('growth constraint',s.simplify(s.integrate((L*E-h)*r**2,(r,0,x))+s.integrate((L-h)*r**2,(r,x,1))-(L*(1+(E-1)*x**3)-h)/3)==0)
    p=s.Poly(2*D.subs(E,2)-1,x)
    check('one root in open unit interval',p.count_roots(0,1)==1 and p.count_roots(0,s.Rational(1,2))==0)
    check('centre sign obstruction',s.expand(inner.subs({m:1,L:12,E:2,r:0}))==1-4*x**2)
    check('positive corrected instance',s.simplify(outer.subs({m:2,L:6,E:2,x:s.Rational(1,2),r:1}))==3)
    return names


def main():
    payload = dict(problem_id="perturbation-free-boundary-problem-arising-230315828", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
