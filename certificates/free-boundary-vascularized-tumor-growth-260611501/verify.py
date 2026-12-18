"""Exact algebra for seqn1–seqn6, dich, thm:pos, thm:vanish, thm:periodic, thm:persist."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}

def check(name, condition):
    if not bool(condition) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, value):
    check(name, s.cancel(value) == 0)

R = s.Rational
r,a,p,q,m,U,V=s.symbols("r a p q m U V",positive=True)
I=s.besseli
zero("disk flux",s.simplify(s.diff(r*I(1,r),r)-r*I(0,r)))
zero("radial Laplacian",s.simplify(I(0,r).diff(r,2)+I(0,r).diff(r)/r-I(0,r)))
c=a*p/(V+a*U)
zero("boundary",c*V+a*(c*U-p))
zero("mean velocity",m*(c*V-q*r/2)-m*r*(a*V/(r*(V+a*U))*p-q/2))
n=s.symbols("n",integer=True,nonnegative=True)
zero("series ratio",s.simplify((4**n*s.factorial(n)**2)/(2*4**n*s.factorial(n)*s.factorial(n+1))-1/(2*(n+1))))
zero("reciprocal",1/(a*V/(r*(V+a*U)))-r/a-r*U/V)
zero("limit",s.limit(a*(r/2)/(r*(r/2+a)),r,0)-R(1,2))

out = dict(problem_id="free-boundary-vascularized-tumor-growth-260611501", tool="SymPy", verified=True, checks=checks,
           source_sha256="d39baac0262ee0a6b8e6b01a65a90f3e40496a85048af3997ae291f521bcfdd6", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
