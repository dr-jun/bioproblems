"""arXiv 1809.09217, Stroh system through stop_cond, lines 383–454
https://arxiv.org/src/1809.09217"""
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
    h=s.symbols('h')
    A=s.Matrix(3,3,s.symbols('a:9'))
    C=s.Matrix(3,3,s.symbols('c:9'))
    check('spring block determinant coefficients for 3 components',
          s.expand((C+h*A).det()).coeff(h,3)==A.det() and (C+h*A).det().subs(h,0)==C.det())
    A=s.diag(0,1,1)
    C=s.diag(1,-2,3)
    check('singular displacement block with regular full transfer',
          A.row_join(-C).col_join(C.row_join(A)).det()!=0)
    check('simple root despite singular chart',s.factor((C+h*A).det())==(h-2)*(h+3))
    check('nonzero boundary vector',(C+2*A)*s.eye(3)[:,1]==s.zeros(3,1))
    return names


def main():
    payload = dict(problem_id="morpho-elastic-tortuous-tumour-vessels-180909217", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
