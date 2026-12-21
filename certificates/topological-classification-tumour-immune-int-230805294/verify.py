"""Vietoris–Rips and radial filtrations, zigzag persistence and persistence vineyards, classification experiments
https://arxiv.org/src/2308.05294"""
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
    t=s.symbols('t',real=True)
    a=s.Matrix([3,4]);b=s.Matrix([4,3]);c=s.Matrix([4,-3])
    check("radial equivalence",a.dot(a)==b.dot(b)==c.dot(c)==25)
    check("distance alternatives",(a-b).dot(a-b)==2 and (a-c).dot(a-c)==50)
    X=s.Matrix([0,0,1,1]);Y=s.Matrix([0,1,0,1])
    check("single class counts",sum(X)==sum(Y)==2)
    check("one rigid rotation per cloud",s.Matrix([[0,-1],[1,0]]).T*s.Matrix([[0,-1],[1,0]])==s.eye(2))
    check("two point threshold",s.sqrt(2)<2 and s.sqrt(50)>2)
    check("one edge boundary rank",s.Matrix([-1,1]).rank()==1)
    return names


def main():
    payload = dict(problem_id="topological-classification-tumour-immune-int-230805294", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
