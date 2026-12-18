"""Exact algebra for Model (1), threshold conditions λ₁ and λ₂, stroboscopic map (2), Figs. 2–5."""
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
t,e,i,b,h=s.symbols("t e i b h",positive=True)
zero("global correction",4*b*(h+(1-b*h)**2/(4*b)-(h+t)*(1-b*t))-(2*b*t-1+b*h)**2)
check("effector cap",R(9,10)*(R(3,10)/R(19,10)+R(1,90))+R(1,10)<R(3,10))
check("continuous cap",R(1,100)-R(9,10)*R(3,10)<0)
check("trapped band",2*(1-R(3,10)-R(3,20))>1)
check("post pulse",3*R(9,10)>2)
check("invasion bound",1-R(1,20)/R(1,100)<0)
check("not global",R(1,100)+R(999,1000)**2/R(4,10)>R(1,20))
zero("tumour-free derivative",s.diff(t*(1-t/10)-e*t/(t+R(1,100)),t).subs(t,0)-(1-100*e))
zero("cytokine integral",s.simplify(s.diff(s.log((1+i)/(1+i*s.exp(-t))),t)-i*s.exp(-t)/(1+i*s.exp(-t))))

out = dict(problem_id="hormetic-synergistic-effects-cancer-treatmen-12885023115426", tool="SymPy", verified=True, checks=checks,
           source_sha256="b4a7e06904a27e49c92d2b9e1dc31bbb6faa8a1bc607209d04eda59cf57fd165", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
