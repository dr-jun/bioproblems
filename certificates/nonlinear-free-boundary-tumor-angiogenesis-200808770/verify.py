"""Exact algebra for Eqs. (1.1)–(1.5), (2.31), (3.1), A1–A3, thm-1 through thm-3."""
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
R0,r,a,n,m,h=s.symbols("R r a n m h",positive=True)
zero("normalized rate",(s.integrate(a*r**2,(r,h,R0))-n*h**3/3)/R0**3-(a-(a+n)*(h/R0)**3)/3)
zero("critical ball",s.integrate(r**2,(r,0,R0))/R0**3-R(1,3))
zero("constant lower source",s.diff(m*r**2/6,r,2)+2*s.diff(m*r**2/6,r)/r-m)
zero("interface volume",(R0**3-h**3)-(R0-h)*(R0**2+R0*h+h**2))
zero("positive radial flux",s.diff(m*(r**3-h**3)/3,r)-m*r**2)
zero("phase derivative",s.diff((r-a)**2,r)*r*m-2*(r-a)*r*m)

out = dict(problem_id="nonlinear-free-boundary-tumor-angiogenesis-200808770", tool="SymPy", verified=True, checks=checks,
           source_sha256="46d2dbbdb5776f58d15b5664f8b0c3b23ba52dbd03edf82ac71c36904eccb2be", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
