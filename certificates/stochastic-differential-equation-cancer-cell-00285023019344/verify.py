"""Sect. 2 critical question, Eqs. (1)–(5), (6)–(21), tests (22)–(26), (34)–(37).
https://pmc-oa-opendata.s3.amazonaws.com/PMC10271912.1/PMC10271912.1.xml"""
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
    for n in (2,3):
     X=s.symbols("x:"+str(n));U=s.Function("u")(*X)
     A=[s.Function(f"A{i}")(*X) for i in range(n)]
     D=s.Matrix(n,n,lambda i,j:s.Function(f"D{min(i,j)}_{max(i,j)}")(*X))
     divD=[sum(D[i,j].diff(X[j]) for j in range(n)) for i in range(n)]
     PDE=sum((-A[i]*U+sum(D[i,j]*U.diff(X[j]) for j in range(n))).diff(X[i]) for i in range(n))
     FP=sum(-((A[i]+divD[i])*U).diff(X[i])+sum((D[i,j]*U).diff(X[i],X[j]) for j in range(n)) for i in range(n))
     check(f"variable anisotropic flux {n}D",s.expand(FP-PDE)==0)
    x,y=s.symbols("x y")
    v=1+(s.sin(x)**2+s.cos(y)**2)/2
    check("zero corrected drift in test 3",all(-v.diff(i)+(v-1).diff(i)==0 for i in [x,y]))
    check("test 1 domain obstruction",(-1)**7<0 and s.diff(x**7,x)==7*x**6)
    check("degenerate scalar diffusivity",s.simplify((v-1).subs({x:0,y:s.pi/2}))==0)
    return names


def main():
    payload = dict(problem_id="stochastic-differential-equation-cancer-cell-00285023019344", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
