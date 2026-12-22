"""Exact checks. PMC7470844, main Eq. (1), Appendix 1 Eqs. (4)–(6) and Table 3, Fig. 4. https://pmc.ncbi.nlm.nih.gov/articles/PMC7470844/"""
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

g,d,t,i,y,z,r=s.symbols("g d t i y z r",real=True)
D=s.Matrix([[1,-1],[1,1]])
S=s.diag(1,-1)
I=s.Matrix([[0,-1],[-1,0]])
A=d*D+t*S+i*I
B=d*D+t*S-i*s.eye(2)
check("printed trace",s.trace(A)-2*d)
check("printed determinant",A.det()-2*d*d+t*t+i*i)
check("intermediate expansion",(s.Matrix([[1,-1]])*I*s.Matrix([1,-1]))[0]-2)
check("corrected trace",s.trace(B)-2*(d-i))
check("corrected determinant",B.det()-(d-i)**2-d**2+t**2)
p=(s.sqrt(5)-1)/2
check("crossing",p**3-p*(1-p))
check("positive frequency",s.simplify(p**6-(1-p)**6-(68*s.sqrt(5)-152)))
check("crossing speed",s.diff(g**3-g*(1-g),g).subs(g,p)-(2-p))
check("radial identity",y*(y*(1-r)-z)+z*(z*(1-r)+y)-(1-r)*(y*y+z*z))
check("angular velocity",y*(z*(1-r)+y)-z*(y*(1-r)-z)-y*y-z*z)
check("static endpoints",s.expand((-y)*(-1-y)*(1-y))-y+y**3)

payload = dict(problem_id="geometric-robust-encoding-dynamical-informat-7554elife55778", tool="SymPy", checks=checks,
               source_sha256="fddba50b3e16eb6851818e92912bd8251d5cca17bf3b0416f5ed44c01d77c1a4", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
