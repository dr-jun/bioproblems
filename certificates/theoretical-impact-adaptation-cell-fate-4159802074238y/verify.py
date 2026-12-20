"""PMC7562916, (1)–(6), Fig. 2–4
https://pmc-oa-opendata.s3.amazonaws.com/PMC7562916.1/PMC7562916.1.xml"""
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
    R,b,z,q,X=s.symbols('R b z q X',positive=True)
    J=s.Matrix([[-1,-1],[b/R,-1/R]])
    check('step linearization',s.expand(R*(z*s.eye(2)-J).det()-R*z**2-(1+R)*z-1-b)==0)
    check('response numerator',s.cancel((z*s.eye(2)-J).inv()[0,0]-(1+R*z)/(R*z**2+(R+1)*z+1+b))==0)
    root=(b-1+s.sqrt((1-b)**2+4*q*b))/(2*b)
    check('positive branch',s.simplify(b*root**2+(1-b)*root-q)==0)
    check('removable endpoint',s.limit(root,b,0,dir='+')==q)
    check('zero feedback cancellation',s.cancel(((z*s.eye(2)-J).inv()[0,0]).subs(b,0)-1/(1+z))==0)
    check('double-pole boundary',s.simplify(((R-1)**2-4*b*R).subs(R,1+2*b+2*s.sqrt(b*(1+b))))==0)
    return names


def main():
    payload = dict(problem_id="theoretical-impact-adaptation-cell-fate-4159802074238y", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
