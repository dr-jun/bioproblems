"""PMC4948767, Table 1, Fig. 2, (2)–(19)
https://pmc-oa-opendata.s3.amazonaws.com/PMC4948767.1/PMC4948767.1.xml"""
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
    a,b,c,d,p,q,r,j,h,k,l,u,v,w=s.symbols('a b c d p q r j h k l u v w')
    J=s.Matrix([[-a,b],[a-c,-d]])
    V=s.Matrix([[-1,1,0,1,0,0],[2,0,1,-1,-1,1]])
    rates=s.diag(p,q,-p-q+r-j,p-q,r,j)
    check('fast drift',V*rates*s.ones(6,1)==s.zeros(2,1))
    S=V*rates*V.T
    check('fast covariance',s.simplify(S-s.Matrix([[2*p,q-3*p],[q-3*p,2*r+4*p-2*q]]))==s.zeros(2))
    X=s.Matrix([[u,v],[v,w]])
    sol=s.solve(list(J*X+X*J.T+S),[u,v,w],dict=True)[0]
    D=J.det()
    for label,e in [('SC',u),('secretory',w)]:
        Y=s.cancel(sol[e]*2*(a+d)*D)
        check(label+' pure imbalance',s.simplify(s.diff(Y,p)-(2*(D+(d-b)*(d-2*b)) if e==u else 2*(2*D+a*c+c*c)))==0)
        check(label+' paired events',s.simplify(s.diff(Y,p)+s.diff(Y,q)-(2*(D+(d-b)**2) if e==u else 2*(D+c*c)))==0)
    V=s.Matrix([[-1,1,-1,0,1,0],[2,0,0,-1,0,1]])
    rates=s.diag(a,b,c,d,a-b+c,d-2*a)
    check('repaired airway drift',s.simplify(V*rates*s.ones(6,1))==s.zeros(2,1))
    J=s.Matrix([[-h,0],[l,-k]])
    yy=(a+c)/h
    yz=(l*yy-2*a)/(h+k)
    zz=(d+a+l*yz)/k
    Y=s.Matrix([[yy,yz],[yz,zz]])
    check('conditional stationary covariance',s.simplify(J*Y+Y*J.T+V*rates*V.T)==s.zeros(2))
    check('19 misses secretion variance',yy.subs({h:1,a:1,c:2})==3 and (1+1+2)/2==2)
    check('19 cilia variance discrepancy',zz.subs({a:1,b:1,c:2,d:3,h:1,k:1,l:-1})==s.Rational(13,2) and s.Rational(3*2+13+3,4)!=s.Rational(13,2))
    return names


def main():
    payload = dict(problem_id="near-equilibrium-calculus-stem-nalpcbi1004990", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
