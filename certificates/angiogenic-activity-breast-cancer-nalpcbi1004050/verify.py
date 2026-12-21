"""Methods, cytokine inference from DN, SP and DP, four displayed equations and median rule
https://pmc-oa-opendata.s3.amazonaws.com/PMC4359163.1/PMC4359163.1.xml"""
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
    from itertools import combinations
    N=s.ones(3)+s.eye(3)
    N=(N/4).col_join(s.ones(1,3)/3)
    k=s.Matrix([1,1,1,2])
    sol=[]
    for g in combinations(range(4),3):
        sub=N.extract(g,[0,1,2])
        check("invertible triple "+str(g),sub.det()!=0)
        sol.append(sub.inv()*k.extract(g,[0]))
    med=s.Matrix([sum(sorted(v[i] for v in sol)[1:3])/2 for i in range(3)])
    check("component medians",med==-s.ones(3,1)/2)
    check("median residual",N*med-k==s.Matrix([-3,-3,-3,-5])/2)
    check("full least squares",((N.T*N).inv()*N.T*k)==5*s.ones(3,1)/4)
    check("clipping violates data",N[:3,:]*s.Matrix([s.Rational(1,100),1,1])!=N[:3,:]*s.Matrix([-1,1,1]))
    return names


def main():
    payload = dict(problem_id="angiogenic-activity-breast-cancer-nalpcbi1004050", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
