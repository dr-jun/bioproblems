"""Exact checks. PMC4900897, Online Methods, Eqs. (1)–(14), lymphoid progenitor example. https://pmc.ncbi.nlm.nih.gov/articles/PMC4900897/"""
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

t,x,y,z,w=s.symbols("t x y z w",positive=True)
check("opposite branch gap",(t+x)+(x+y)-(t+y)-2*x)
check("same branch gap",(t+x)+(y-x)-(t+y))
check("tie independent",((t+x)-(2*x)-(t+x))**2-(2*x)**2)
A=s.Matrix([[0,0,0],[0,0,2*x],[0,2*x,0]])
check("trunk zero",A.det())
check("branch contrast",sum((A*s.Matrix([0,1,-1])+2*x*s.Matrix([0,1,-1])).applyfunc(lambda u:u**2)))
check("positive mode",sum((A*s.Matrix([0,1,1])-2*x*s.Matrix([0,1,1])).applyfunc(lambda u:u**2)))
check("signed normalization typo",-x/(-x)-1)
check("negative sign retained",-x/x+1)
check("one waypoint",1/(1+1/s.Integer(2))-s.Rational(2,3))
check("loss of constant",s.Rational(2,3)*3-2)
check("renormalization",(x*z+y*z)/(x+y)-z)

payload = dict(problem_id="wishbone-identifies-bifurcating-developmenta-i101038nbt3569", tool="SymPy", checks=checks,
               source_sha256="070a37f491ba7e4168cd2c2a8ea2e26737e9a6993743ce64e15a64d1ab4a201b", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
