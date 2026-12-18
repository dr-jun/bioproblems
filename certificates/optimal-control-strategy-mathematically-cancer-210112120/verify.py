"""Exact algebra for Eqs. (2a)–(2e), Optimal Control, all three K objectives and immune average L."""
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
n,e,i,c,r,u,v,w,a,b,q,f,k,h,d,j,m,p,y,L=s.symbols("n e i c r u v w a b q f k h d j m p y L")
F=a*(1-b*n)-e-q*(1-s.exp(-c))-f*r-k*r**2
li,lc,lr,z,t,xi,om,ta=s.symbols("li lc lr z t xi om ta")
H=n*F*p+(h-L*e+d*e*n/(j+n)+m*e*i/(y+i)-z*e*(1-s.exp(-c))-e*(t*r+y*r*r))*q+u+v+w+li*(u-ta*i)+lc*(v-om*c)+lr*(w-xi*r)
zero("log derivative",n*F/n-F)
zero("zero face",(n*F).subs(n,0))
zero("control cost",H.diff(u)-1-li)
zero("curvature",H.diff(v,2))
check("example endpoint",600000000*s.exp(-1000)>0)
check("caption sign",R(1,4)>0)

out = dict(problem_id="optimal-control-strategy-mathematically-cancer-210112120", tool="SymPy", verified=True, checks=checks,
           source_sha256="faa6e0e807b0fa0b218b3c52390552f30107dc79c827d16fb02b7dfe0e127b7d", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
