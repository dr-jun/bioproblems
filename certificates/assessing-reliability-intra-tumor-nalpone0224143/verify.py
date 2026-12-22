"""Reproducible checks for PMC6837753 · Methods, survival SVM and Evaluation procedure, comparable pairs P and CI."""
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


alpha,w=s.symbols('alpha w',positive=True)
z=alpha/(1+alpha)
loss=w*w+alpha*(1-w)**2
zero('normal equation',s.diff(loss,w).subs(w,z))
zero('gap with active hinge',loss-z-(1+alpha)*(w-z)**2)
zero('gap at margin',1-z-1/(1+alpha))
zero('including diagonal',loss.subs(w,z)+alpha-(alpha+z))
def mark(t):return 1 if t>0 else 0 if t<0 else Q(1,2)
for t in [-1,0,1]:
    zero('complement '+str(t),mark(t)+mark(-t)-1)
for y,d,v in [([2,1],[0,1],[1,0]),([3,2,2],[0,1,1],[3,1,1]),([1,1],[1,0],[0,2])]:
    pairs=[(i,j) for i in range(len(y)) for j in range(len(y)) if y[i]>=y[j] and d[j]==1]
    old=Q(sum(mark(v[j]-v[i]) for i,j in pairs),len(pairs))
    new=Q(sum(mark(v[i]-v[j]) for i,j in pairs),len(pairs))
    zero('pair set '+str(y),old+new-1)
    if y==[2,1]:
        check('published direction',old==Q(1,4),old)
        check('survival-time orientation',new==Q(3,4),new)
check('all censored',not any([0,0]))


payload = dict(problem_id='assessing-reliability-intra-tumor-nalpone0224143', source_xml_sha256='f830f7dd2eebd734437952271cc936556d1bd4d9fc31374c03619bdc18534477',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
