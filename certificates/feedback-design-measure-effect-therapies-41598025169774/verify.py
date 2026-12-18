"""Exact algebra for Eqs. (4)–(5), (31)–(37), Lemma 4.1 and Theorem 4.5."""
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
t,l=s.symbols("t l",positive=True)
D=t*l/(50*(t+l))
U=1+2*t-5*t**2/(1+t**2)
zero("loss",U-(1+2*t*(t-1)**2)/(1+t*t))
P=D**2*t**2/(1+D**2*t**2)
zero("elasticity",l*P.diff(l)-2*P*(1-P)*t/(l+t))
zero("invasion",R(8,5)-R(1,2)-1-R(1,10))
for i,m,n in [(0,0,1),(1,0,-1),(3,R(3,50),1),(6,0,-1)]:
    check("sign "+str(i),n*(R(11,10)-R(i,5)-1/U.subs(t,i)-m)>0)
check("L slope bound",R(1,10)*R(3,2)+R(1,2)<2)
check("C typo",1-(1+R(1,2))/(1-R(1,2))!=0)
zero("C corrected",1-(1+R(1,2))*R(2,3))
zero("reverse log",s.diff(t-1-s.log(1/t),t)-1-1/t)
zero("correct log",s.diff(t-1-s.log(t),t)-1+1/t)

out = dict(problem_id="feedback-design-measure-effect-therapies-41598025169774", tool="SymPy", verified=True, checks=checks,
           source_sha256="851b7c8865136ee4d3683cce1f157ffb9dd7733325ae3b2e763f7c5a66d2c808", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
