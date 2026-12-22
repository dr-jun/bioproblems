"""Reproducible checks for PMC12133594 · Fig. 2g, Methods Eqs. (1)–(7) and Supplementary Fig. 7."""
import hashlib
import json
from pathlib import Path
import sympy as s
Q = s.Rational
checks = {}


def check(name, predicate, value=True):
    if not bool(predicate) or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expression):
    check(name, s.simplify(expression) == 0, 0)


R,c,d,b,g,k,l,z=s.symbols('R c d b g k l z',positive=True)
h=4*R/3
H=4*R
A=s.pi*R**2
S=2*s.pi*R*h
C=s.pi*R*s.sqrt(H**2+R**2)
zero('cylinder volume',A*h-4*s.pi*R**3/3)
zero('cone volume',A*H/3-4*s.pi*R**3/3)
zero('lateral area',C-s.sqrt(17)*A)
zero('net area',4*A-(2*A+S)+2*A/3)
zero('two step area',(A+C-(2*A+S))+(4*A-(A+C))+2*A/3)
W1=(g-b)*(-A)-c*(-S/2)+k*(-2*A/3)
W2=(b-g)*(-A)-d*(-S/2)+l*(-2*A/3)
zero('barrier difference',(W1-W2)/A-2*(b-g)-Q(4,3)*(c-d)+Q(2,3)*(k-l))
zero('cross adhesion cancellation',(W1+z)-(W2+z)-(W1-W2))
for name,B,G,K,L,sgn in [('reversal',1,2,1,1,-1),('tie',1,1,3,1,0),('winner',1,1,1,1,1)]:
    val=((W1-W2)/A).subs({c:2,d:1,b:B,g:G,k:K,l:L,R:10})
    check(name,s.sign(val)==sgn,val)


payload = dict(problem_id='force-transmission-is-master-41563025021509', source_xml_sha256='8e28bdadc8c053f754c99c82ff8062c529d9fc945f61e1de9ba03a86a4843734',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
