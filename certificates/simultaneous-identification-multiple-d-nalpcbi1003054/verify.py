"""Independent mathematical checks. PMC3662702, Multi-Dendrix (1)–(7), disjoint gene sets and permutation distance."""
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

from itertools import product
rows=((0,1,0),)
def weight(columns):
    counts=[sum(r[j] for j in columns) for r in rows]
    return sum(2*int(a>0)-a for a in counts)
sets=[{j for j,x in enumerate(m) if x} for m in product(range(2),repeat=3) if any(m)]
def best(n):
    return max(weight(a)+weight(b) for a in sets for b in sets if a!=b and not (a&b&set(range(n))))
same('printed patient bound',best(1),2)
same('all gene constraints',best(3),1)
for h in range(7):
    same('coverage '+str(h),max(2*c-h for c in (0,1) if c<=h),2*int(h>0)-h)
path=({1},{0})
d=[sum(len(path[p[j]]^{j}) for j in range(2)) for p in ((0,1),(1,0))]
check('min versus permutation',d==[4,0])
check('duplicate column indistinguishability',weight({0})==weight({2}))

report = dict(problem_id="simultaneous-identification-multiple-d-nalpcbi1003054", tool="sympy-"+s.__version__, verified=True,
              source_sha256="d9186594b1900edca7628f2a9fc4d78f245590471ee7d7b804bc567f556175db", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
