"""Independent mathematical checks. PMC4091710, Clomial (1)–(14), generative model, E and M steps, convergence and model selection."""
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
A=s.eye(2)
B=s.Matrix([[1,0],[1,1]])
P=s.Matrix([[0,Q(3,20),Q(5,20)],[0,Q(5,20),Q(7,20)]])
H=B.inv()*P
check('distinct genotypes',A!=B and A[:,::-1]!=B)
check('positive normal fraction',all(min(v)>=0 and sum(v)<1 for Z in [P,H] for v in Z.columnspace()) and min(H)>=0)
check('same allele fractions',A*P/2==B*H/2)
check('joint maximizers at depth forty',20*A*P==s.Matrix([[0,3,5],[0,5,7]]))
check('different total fractions',sum(P[:,1])!=sum(H[:,1]))
w,x=s.symbols('w x',positive=True)
same('row convex mixture',sum(w**sum(z)*(1-w)**(2-sum(z)) for z in product((0,1),repeat=2)),1)
same('posterior heterozygote',Q(3,8)/(Q(1,2)+Q(3,8)),Q(3,7))
check('log versus expected log',Q(7,8)**2>Q(3,4))
same('zero score upper bound',s.diff(x**3*(1-x)**37,x).subs(x,Q(3,40)),0)
same('binomial derivative',s.diff(x**3*(1-x)**37,x),x**2*(1-x)**36*(3-40*x))
same('normalized stopping correction',(Q(-8)+10)/10,Q(1,5))
same('printed wrong sign',(Q(-8)+10)/(-10),Q(-1,5))

report = dict(problem_id="inferring-clonal-composition-multiple-nalpcbi1003703", tool="sympy-"+s.__version__, verified=True,
              source_sha256="ffb01973cd8104559942f2fa99e013b2adb53f7b5fae7a6fad7cfbd995424e1b", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
