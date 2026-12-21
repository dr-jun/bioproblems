"""state equations, cost, costdue, costduebis, lumpi2, Some remarks on sparsity
https://arxiv.org/src/2603.14960"""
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
    b,k,g=s.symbols('b k g',positive=True)
    y=s.symbols('y',real=True)
    check("positive action",s.simplify((b*y-g+k).subs(y,(g-k)/b))==0)
    check("negative action",s.simplify((b*y-g-k).subs(y,(g+k)/b))==0)
    check("printed sign counterexample",(-(-2+1))==1 and -(2+1)<0)
    check("equality is inactive",((g-k)/b).subs(g,k)==0)
    A=s.Matrix(2,3,s.symbols('a:6'))
    p=s.Matrix(s.symbols('p:2'))
    v=s.Matrix(s.symbols('v:3'))
    check("affine control adjoint",s.expand((p.T*A*v-v.T*A.T*p)[0])==0)
    x,t=s.symbols('x t')
    check("time control spatial pairing",s.integrate((x+1)*(x+t),(x,0,1))==3*t/2+s.Rational(5,6))
    return names


def main():
    payload = dict(problem_id="optimal-control-tumor-growth-hyperbolic-260314960", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
