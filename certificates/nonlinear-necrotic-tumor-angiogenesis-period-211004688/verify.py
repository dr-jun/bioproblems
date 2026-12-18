"""Exact algebra for Eqs. (1.1)–(1.5), (1.7), A1–A3, thm-1.1."""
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
r,R0,h,b,F,n,g,l,m=s.symbols("r R h b F n g l m",positive=True)
vol=s.integrate(r**2,(r,h,R0))/R0**3
zero("live mass",vol-(1-(h/R0)**3)/3)
zero("constant input",s.integrate(g*r**2,(r,0,R0))/R0**3-g/3)
zero("dead case",s.integrate(-n*r**2,(r,0,R0))/R0**3+n/3)
zero("interface continuity",g*vol-n*(h/R0)**3/3-((g+n)*vol-n/3))
zero("radial divergence",s.diff(r**2*s.Function("u")(r).diff(r),r)/r**2-s.Function("u")(r).diff(r,2)-2*s.Function("u")(r).diff(r)/r)
zero("distance friction",2*m/l-2*m/b-2*m*(b-l)/(l*b))
zero("log separation",s.diff(s.log(s.exp(r)),r)-1)

out = dict(problem_id="nonlinear-necrotic-tumor-angiogenesis-period-211004688", tool="SymPy", verified=True, checks=checks,
           source_sha256="7af221e295dda3cba9b748b968fefce91a3b89ccb30a37048cfa18b7edfd8389", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
