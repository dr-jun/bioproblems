"""Independent mathematical checks. PMC3287488, Reprogramming Markov Chain, Fig. 2, Table 1, Additional file 1 transition probabilities."""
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

U=s.Matrix([[4,1,0,0],[2,3,1,0],[4,Q(2,5),Q(6,5),Q(16,5)],[8,4,2,0]])/15
r=s.Matrix([0,0,Q(1,75),Q(1,15)])
d=s.Matrix([10,9,6,0])/15
one=s.ones(4,1)
check('row mass',U*one+r+d==one)
check('strict contraction in row norm',max(U*one)==Q(14,15))
F=(s.eye(4)-U).inv();p=F*r
check('exact success probabilities',p==s.Matrix([31,341,4030,9240])/128928)
check('no residual mass',F*d+p==one)
check('first passage',U*p+r==p)
g=2*F*p
check('cycle-weighted success',U*g+2*p==g)
for i,(rate,cycles) in enumerate([('0.024','8.72'),('0.26','6.00'),('3.13','3.42')]):
    check('table probability '+str(i+1),abs(100*p[i]-Q(rate))<Q(1,2000 if i==0 else 200))
    check('table time '+str(i+1),abs(g[i]/p[i]-Q(cycles))<Q(1,200))
check('shortest path',r[0]==(U*r)[0]==0 and (U**2*r)[0]==Q(1,16875))
check('monotone with initial level',0<p[0]<p[1]<p[2]<1)
check('time is conditional',g[0]/p[0]>2*(F*one)[0])

report = dict(problem_id="markov-model-induced-pluripotency-6175205095s2s8", tool="sympy-"+s.__version__, verified=True,
              source_sha256="99756ad5c44d3f02d262a369be6bef64f554c9af3fe30fd624f883e68a5dfa49", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
