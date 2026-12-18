"""Exact algebra for problem, parameters, uniformlaw, systempureimaginaryroot, conditionhopfbifurcation and theoremhopfbifurcation."""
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
def CS(w):
    z=-R(7,5)-7*w*s.I
    check('radius '+str(w),s.expand(z*s.conjugate(z))<4)
    poly=sum((s.expand(z**j)/s.factorial(j+1) for j in range(26)),s.Integer(0))
    return s.re(poly),-s.im(poly)
err=R(2**26,s.factorial(27))
c0,_=CS(0)
check('weighted mass',R(538,1000)<c0-err and c0+err<R(54,100))
Bmin=R(1,20)/(2*(c0+err)-1)
Bmax=R(1,20)/(2*(c0-err)-1)
lo,hi=R(193289,10**6),R(193290,10**6)
c1,s1=CS(lo)
c2,s2=CS(hi)
check('left',c1-err+(s1-err)/(20*lo)>R(1,2))
check('right',c2+err+(s2+err)/(20*hi)<R(1,2))
bl=lo/(2*(s1+err))
bh=hi/(2*(s2-err))
check('slope window',R(38813,100000)<bl and bh<R(38815,100000))
check('exponent window',R(2528,1000)<(1+bl/Bmax)/(1-Bmin/R(177,100)) and (1+bh/Bmin)/(1-Bmax/R(177,100))<R(2529,1000))
check('period',R(325,10)<2*R(314159,100000)/hi and 2*R(314160,100000)/lo<R(326,10))
check('frequency cutoff',7*2*R(39,100)*R(54,100)<3)
b,w,W,C,S,P,Q=s.symbols('b w W C S P Q',positive=True)
zero('crossing',s.re((1-2*C+2*s.I*S)*(1-2*b*Q-2*b*s.I*P))-((1-2*C)*(1-2*b*Q)+4*b*P*S))

out = dict(problem_id="mathematical-hematopoiesis-process-application-09042493", tool="SymPy", verified=True, checks=checks,
           source_sha256="cc525b818e1c3436262f211916aa052940705ad3fa9c52f5fdb2f7e6ff93aca2", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
