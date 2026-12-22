"""Independent mathematical checks. 2510.18589, Inheritance entropy, SKH model, GW extinction, mutation lag and RR null ensemble."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

p,q,z,x,y=s.symbols('p q z x y',positive=True)
same('W mass',1-p+p*(1-q)+p*q,1)
same('M literal defect',1-q+p-1,p-q)
same('M repaired',1-q+q,1)
same('extinction polynomial',q+(1-q)*z*z-z,(z-1)*((1-q)*z-q))
same('GW extinction', (q+(1-q)*z*z).subs(z,q/(1-q)),q/(1-q))
same('no exit before j',sum(q*(1-q)**j for j in range(5))+(1-q)**5,1)
a,b=p*q,q
w=(1-p)/(1-p*q)
U=w*a**2+(1-w)*b**2
V=w*(1-a)**2+(1-w)*(1-b)**2
M=w*a*(1-a)+(1-w)*b*(1-b)
same('sibling association',U*V-M**2,w*(1-w)*(a-b)**2)
for i,v in enumerate([U,V,M]):same('family probability '+str(i),v.subs({p:Q(1,2),q:Q(1,2)}),[Q(1,8),Q(11,24),Q(5,24)][i])
same('null grouped probability',Q(2,6),Q(1,3))
same('two balanced branches',-2*Q(1,2)*s.log(Q(1,2)),s.log(2))
same('survival pair correction',1-(1-x)**2-x,x*(1-x))
g,m=s.symbols('g m')
for i in [1,2,5]:
    same('mixed genealogy '+str(i),(g-m)*sum(g**(i-j)*m**j for j in range(i+1)),g**(i+1)-m**(i+1))

report = dict(problem_id="inheritance-entropy-model-independent-251018589", tool="sympy-"+s.__version__, verified=True,
              source_sha256="535cb2e7fc95e3736cbaa41757ecb1be5b6b4f9690dec1d383d93f6251a145aa", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
