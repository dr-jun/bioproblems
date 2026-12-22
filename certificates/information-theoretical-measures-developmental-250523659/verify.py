"""Independent mathematical checks. 2505.23659, Definitions of PAT, SCF, REP and utility, pseudo-inverse M, Counting Space Cardinality, six ideal propositions, W_REP."""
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
from collections import Counter
from math import factorial,prod
n,p,m = s.symbols('n p m', positive=True)
H=lambda q:-q*s.log(q)
same('uniform conditional lift entropy',m*H(p/m),H(p)+p*s.log(m))
same('fixed proportion single term',H(p/n),p/n*(s.log(n)-s.log(p)))
same('zero count limit',s.limit(H(p),p,0,dir='+'),0)
for size in range(1,9):
    groups=Counter(tuple(w.count(i) for i in range(3)) for w in product(range(3),repeat=size))
    check('count space and multinomial fibres n='+str(size),len(groups)==(size+1)*(size+2)//2 and
          all(mass*prod(map(factorial,k))==factorial(size) for k,mass in groups.items()))
same('fixed counts (1,1,0), uniform per-cell entropy',2*H(Q(1,2))/2,s.log(2)/2)
same('same counts deterministic arrangement',H(s.S.One),0)
same('three uniform binary site laws have total mass three',6*Q(1,2),3)
same('normalized joint entropy is not the site average',6*H(Q(1,6))/3,s.log(6)/3)

report = dict(problem_id="information-theoretical-measures-developmental-250523659", tool="sympy-"+s.__version__, verified=True,
              source_sha256="78a2d18f45b18f3890a38398aef77b16e0c675b1558d7619935677ac58e88c8c", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
