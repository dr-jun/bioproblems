"""Exact algebra for BEAM equations, foldbif, Appendix B, relapse and immune persistence sections."""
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
b,H,d,q=s.symbols("b H d q",positive=True)
f=b**2-(H-d)*b+d*H
g=H**2-2*b*H-b*b
zero("fold polynomial",g-(H+b)*(H-d-2*b)-f)
zero("scaling",f-(H+b)*(d-b*(H-b)/(H+b)))
zero("derivative",s.diff(b*(H-b)/(H+b),b)-g/(H+b)**2)
zero("fold",f.subs({d:H*(3-2*s.sqrt(2)),b:H*(s.sqrt(2)-1)}).expand())
zero("response",d-2*b**2*H/(H+b)**2-b*g/(H+b)**2-f/(H+b))
check("effector total",2**5-1+R(3,2)*2**5==79)
check("unphysical discriminant",R(1,4)-12+16>0)

out = dict(problem_id="mathematical-immune-persistence-relapse-pathwa-260817955", tool="SymPy", verified=True, checks=checks,
           source_sha256="3cd578c480215193c95cbbc30d89ab50689f127bf0c624f37e882fe3c2ca939b", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
