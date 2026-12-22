"""Exact checks. PMC10645512, Methods, influence matrix, team strength, RACIPE and BC. https://pmc.ncbi.nlm.nih.gov/articles/PMC10645512/"""
from pathlib import Path
import hashlib
import json
import sympy as s

checks = []
def check(name, expr):
    v = s.simplify(expr)
    if v != 0:
        raise ArithmeticError((name, v))
    checks.append(dict(identity=name, residual=str(v)))

A=s.Matrix([[0,-1,1],[1,0,1],[1,1,0]])
U=A.applyfunc(abs)
for l in range(1,5):
    P,Q=A**l,U**l
    check(f"walk bound {l}",sum(int(bool(abs(v)>w)) for v,w in zip(P,Q)))
    check(f"walk parity {l}",sum((v+w)%2 for v,w in zip(P,Q)))
check("zero denominator exists",U[0,0]**2+A[0,0]**2)
check("two paths cancel",(A**2)[0,0])
w=[81,16,1]
n=sum(w)
m=s.Rational(sum(i*v for i,v in enumerate(w)),n)
def moment(k):
    return sum((i-m)**k*v for i,v in enumerate(w))/n
sk2=moment(3)**2/moment(2)**3
ex=moment(4)/moment(2)**2-3
bc=(1+sk2)/(ex+s.Rational(3*(n-1)**2,(n-2)*(n-3)))
check("one mode above the cutoff",bc-s.Rational(1090689768160,1342221667721))
check("Pearson moment remainder",sum(w[i]*((i-m)**2-moment(3)/moment(2)*(i-m)-moment(2))**2 for i in range(3))/n -moment(4)+moment(3)**2/moment(2)+moment(2)**2)

payload = dict(problem_id="systems-level-mutually-antagonistic-98rsif20230389", tool="SymPy", checks=checks,
               source_sha256="8f0cefb84e4043ddc17523bbc9ac0cf890e11b296480fcd8283fefa36080ff96", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
