"""Exact checks. PMC13578713, supplementary 41540_2026_766_MOESM1_ESM.pdf, §§1–3, pp. 2–5. https://pmc.ncbi.nlm.nih.gov/articles/PMC13578713/"""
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

R=s.symbols("R0:29",nonnegative=True)
P=R[3]+R[27]-R[2]-R[5]
A=R[1]+R[2]-R[4]-R[27]-R[5]
C=R[1]+R[2]-R[4]-R[27]-R[3]
check("printed discrepancy",P+A-(R[1]-R[4]-R[5])-R[3]+R[5])
check("correct balance",P+C-R[1]+R[4]+R[5])
check("transition witness",(P+A).subs({r:int(r==R[3]) for r in R})-1)
check("WEE1 pool",(R[6]+R[21]-R[8]-R[7]-R[20])+(R[8]+R[7]+R[19]-R[6]-R[18])+(R[20]+R[22]-R[21]-R[26]-R[25])+(R[18]+R[26]+R[25]-R[19]-R[22]))
check("CDC25C pool",R[12]+R[13]-R[28]-R[14]-R[15]+R[16]+R[14]+R[28]-R[17]-R[13]-R[12]-R[16]+R[17]+R[15])
for j,step in {1:(0,1),2:(-1,1),3:(1,-1),4:(0,-1),5:(-1,0),27:(1,-1)}.items():
    check("complex balance for reaction "+str(j),P.coeff(R[j])+C.coeff(R[j])-sum(step))

payload = dict(problem_id="patient-specific-modeling-g2-41540026007664", tool="SymPy", checks=checks,
               source_sha256="a2d30d585186999c2447029b4458bf43d7942dbedda1ee9fb6f43764d094d825", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
