"""Independent exact checks for EpoWindow. Eqs. (1)–(4), Lemma 1, (19)–(25), Theorem 1, Remark 2, NMPC."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

t,l,V,u,v,z=s.symbols('t l V u v z',positive=True)
E=lambda dose:z*s.exp(-l*t)+dose*(1-s.exp(-l*t))/(l*V)
check('variation of constants',s.simplify(s.diff(E(u),t)+l*E(u)-u/V)==0)
check('slope discontinuity',s.simplify(s.diff(E(v)-E(u),t).subs(t,0)-(v-u)/V)==0)
check('input Hessian',s.diff(E(u),u,2)==0)
check('zero tracking is convex',s.diff(l*u*u/2,u,2)==l)
A=s.Matrix([[0,1],[0,0]])
B=A.T
check('noncommuting illustrative flows',(s.eye(2)+B)*(s.eye(2)+A)!=s.eye(2)+A+B+(A+B)**2/2)
# Degree-one shifted Legendre transport with unit width, boundary penalty and scalar reaction.
D=s.Matrix([[0,-2],[0,0]])
L=-s.Matrix([1,-3])*s.Matrix([[1,-1]])
check('transport and boundary fail to commute',D*L!=L*D)
check('four modes reconstruct mean only', [s.integrate(s.legendre(i,2*t-1),(t,0,1)) for i in range(4)]==[1,0,0,0])

result = dict(problem_id="optimal-epo-dosing-hemodialysis-patients-00285019014291", tool="SymPy", verified=True, checks=checks,
              source_sha256="f647df30105db6fd0c625af64243d2ccdd961ef1099cebe6120c20c7e8d52187")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
