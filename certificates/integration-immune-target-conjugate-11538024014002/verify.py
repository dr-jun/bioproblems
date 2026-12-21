"""Models (1a)–(4b), Table 1, Figs. 2–6, extinction and damping
https://pmc-oa-opendata.s3.amazonaws.com/PMC11698905.1/PMC11698905.1.xml"""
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
    a,b,r,d,g,h=s.symbols("a b r d g h",positive=True)
    w=a+b
    L=(h+b*r)/a
    E=r*w/(a*g)
    T=d*r*w/(g*h)
    C=g*E*T/w
    check("coexistence",all(s.cancel(t)==0 for t in (L*T-g*E*T+a*C-d*E,r*T-g*E*T+b*C,g*E*T-w*C)))
    J=s.Matrix([[-d-g*T,L-g*E,a],[-g*T,r-g*E,b],[g*T,g*E,-w]])
    p=J.charpoly().all_coeffs()
    check("gamma cancels at coexistence",all(s.cancel(c.diff(g))==0 for c in p))
    check("constant term",s.factor(p[3])==d*r*w)
    K=s.Matrix([[-d-g*b*T/w,L-g*b*E/w],[-g*a*T/w,r-g*a*E/w]])
    check("reduced damping",s.cancel(K.trace()+d*a*L/h)==s.cancel(K.det()-d*r)==0)
    for t,z in [(s.Rational(1,2),[1,s.Rational(47,2),0,9]),(1,[1,s.Rational(29,2),s.Rational(9,2),9])]:
        check("stability test h="+str(t),[s.simplify(c.subs({a:2,b:1,r:3,d:1,h:t})) for c in p]==z)
    check("Table 1 release swap",s.expand((b*C-a*C)-(b-a)*C)==0 and s.cancel((b*C-a*C).subs({a:2,b:1,r:3,d:1,g:1,h:1}))==-s.Rational(27,2))
    return names


def main():
    payload = dict(problem_id="integration-immune-target-conjugate-11538024014002", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
