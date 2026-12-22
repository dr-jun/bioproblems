"""Exact checks. PMC4986247, Additional file 1 (9),(10),(25)–(28), cell fate decision. https://pmc.ncbi.nlm.nih.gov/articles/PMC4986247/"""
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

a,b,w,d,i,j,n,p,c,h,r=s.symbols('a b w d i j n p c h r',positive=True)
A=a+c*n/(n+w)
P=A/(A+b)
check("blocked activation slope",P.diff(w)+c*n*b/(n+w)**2/(A+b)**2)
check("constitutive Chk2 activation",s.diff(a,p))
check("transcription dependence distinct from activation",s.diff(i*h/(h+p),p)+i*h/(h+p)**2)
pi=s.Matrix([b*b,2*A*b,A*A])/(A+b)**2
G=s.Matrix([[-2*A,b,0],[2*A,-A-b,2*b],[0,A,-2*b]])
for k,v in enumerate(G*pi):
    check(f"two-copy balance {k}",v)
check("two-copy mean",pi[1]+2*pi[2]-2*P)
R=s.Matrix([b*b,A*b,A*A])/(b*b+A*b+A*A)
for k,v in enumerate(s.Matrix([[-A,b,0],[A,-A-b,b],[0,A,-b]])*R):
    check(f"bounded constant propensity alternative {k}",v)
check("sustained fixed-input transcript difference",2*i*P/d-2*i*P/(d+j)-2*i*P*j/(d*(d+j)))
check("two allele transcript variance",i**2*(2*P*(1-P)/(d+A+b))/d-2*i**2*A*b/((A+b)**2*d*(d+A+b)))

payload = dict(problem_id="mathematical-model-atm-p53-s1291801602930", tool="SymPy", checks=checks,
               source_sha256="b6e84d120e7887c9fc1ec0ef081bb293dc696b9d88bac8c1e5d9624898f1f4a0", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
