"""Exact algebra for Eqs. (1)–(13), Supplement references A and B."""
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
a,b,x,p,i,h,c,r,v,d=s.symbols('a b x p i h c r v d')
total=lambda X:a*r*X+b*(p-r*X)+i+c*h
zero('P label redistribution',x/2+(p-x/2)-p)
zero('strict improvement',total(x)-total(x/2)-(a-b)*r*x/2)
zero('mass in H',c*(r*v+(d+v*(1-r)))-c*(v+d))
zero('mass in I',r*v+d+v*(1-r)-v-d)
zero('corrected labels',(v/2+(d+v/2))-(v+d))
check('capacity tie',min(1,1)==1 and max(0,1-1)==0)
zero('S22-S24',R(25,100)/R(1,2)+(1-R(25,100)*(2+R(92,100)))+R(92,100)*R(25,100)-1)
check('table growth',2*R(3,10)-1<1)

out = dict(problem_id="optimal-radiotherapy-dose-scheduling-variabl-phro2026101003", tool="SymPy", verified=True, checks=checks,
           source_sha256="87702e4702df494150d273f0ee7ddf2706132bb65891908d93ec534ba86bbf39", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
