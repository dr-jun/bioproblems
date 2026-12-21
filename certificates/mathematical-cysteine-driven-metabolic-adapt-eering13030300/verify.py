"""PMC13024212, (3)–(7), (11)–(12), §6.5–6.6 (18)–(19)
https://pmc-oa-opendata.s3.amazonaws.com/PMC13024212.1/PMC13024212.1.xml"""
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
    C,G,R,S,A,H,k,p,q,m,n,u,v,w,y,b,d,f,g,l,o,x=s.symbols('C G R S A H k p q m n u v w y b d f g l o x',positive=True)
    J=p*C/(m+C)
    L=q*C/(n+C)
    F=s.Matrix([u-J-L-k*C,(1+v*H)*J-w*G*R,(1+y*H)*b-w*G*R,L-d*S,f*G*(1-H)+g*S-l*A])
    check('compatibility',s.simplify(F[1]-F[2]-(J-b)-(v*J-y*b)*H)==0)
    M=F.jacobian([C,G,R,S,A])
    check('full spectrum',s.cancel(M.charpoly(x).as_expr().subs(s.Symbol('x'),x)-x*(x-M[0,0])*(x+w*(G+R))*(x+d)*(x+l))==0)
    check('counterexample positive sources at C=1',F[0].subs({u:2,k:1,m:1,n:1,p:1,q:1,C:1})==0 and (F[1]-F[2]).subs({p:1,C:1,m:1,H:0,b:1})==-s.Rational(1,2))
    check('H endpoints and interior',s.solve(s.Rational(1,2)*(1+2*H)-s.Rational(3,4)*(1+H/2),H)==[s.Rational(2,5)])
    check('positive hyperbola',s.simplify(F[2].subs(R,b*(1+y*H)/(w*G)))==0)
    return names


def main():
    payload = dict(problem_id="mathematical-cysteine-driven-metabolic-adapt-eering13030300", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
