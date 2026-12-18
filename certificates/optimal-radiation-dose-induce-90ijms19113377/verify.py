"""Exact algebra for Eqs. (1)–(10), Table 1, §2.3 and Fig. 4A–D."""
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
n,D,U,V,C,A,I,S,p,w,r,z,t=s.symbols("n D U V C A I S p w r z t",positive=True)
zero("jump",C*S+A+C*(1-S)*(1-p)+I+C*(1-S)*p-C-A-I)
zero("local balance",r*C*(1-V/U)-w*C+r*C*V/U+w*C-r*C)
zero("recruitment",(1+w*I/V)*V-V-w*I)
zero("BED inverse",s.expand(n*(s.sqrt(100+20*U/n)-10)*(1+(s.sqrt(100+20*U/n)-10)/20)-U))
zero("BED factor",n*D*(1+D/20)-n*U*(1+U/20)-n*(D-U)*(1+(D+U)/20))
zero("AI quadratic",s.expand(s.log(R(14173,1000))-z-(z-R(2448,1000))**2/R(232,1000)-(s.log(R(14173,1000))-R(2448,1000)+R(232,4000)-(z-R(2332,1000))**2/R(232,1000))))
H=t+s.exp(-t)-1
zero("repair curvature",4*H-t*s.diff(t*H.diff(t),t)-(3*t-4+(4+t-t**2)*s.exp(-t)))
zero("curvature second derivative",s.diff(4*H-t*s.diff(t*H.diff(t),t),t,2)-t*(5-t)*s.exp(-t))
zero("jump BED40",2*(s.sqrt(500)-10)*(1+(s.sqrt(500)-10)/20)-40)
check("rate inequality",R(232,1000)*4<2)
check("BED window",5*10*(1+R(10,20))>60 and 4*10*(1+R(10,20))==60)
check("total window",4*13<60 and 5*12==60)

out = dict(problem_id="optimal-radiation-dose-induce-90ijms19113377", tool="SymPy", verified=True, checks=checks,
           source_sha256="f89565dfd6446dcae63e9ede1872dc58736f478ae00034cd3120a8b7cf3abe09", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
