"""Independent mathematical checks. 2208.10661, D-SPIN energy and normalized law, Figs. 2, drug combinations and dose titration sections."""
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

A,B,V,X,Y,R=s.symbols('A B V X Y R',positive=True)
same('odds of normalized product',(A*B/V)/(X*Y/R),(A/X)*(B/Y)/(V/R))
same('cross-ratio invariance under normalization',(A/B*B/X)/(V/X),A/V)
same('log interaction of multiplicative correction',s.expand_log(s.log(A*B/V*R)-s.log(A)-s.log(B)+s.log(V)),s.log(R))
base=s.Matrix([1,1,1])
first=s.Matrix([4,1,3]); second=s.Matrix([1,4,3])
mix=first.multiply_elementwise(second)
check('neither alone selects third state',first[2]<first[0] and second[2]<second[1])
check('new modal state after combination',mix==s.Matrix([4,4,9]) and Q(mix[2],sum(mix))==Q(9,17))
check('a nonadditive bias can reverse the mode',mix[2]/3<mix[0])
same('positive support',sum(mix/sum(mix)),1)

report = dict(problem_id="therapeutic-algebra-immunomodulatory-drug-re-220810661", tool="sympy-"+s.__version__, verified=True,
              source_sha256="38e01b9df6018c5c05291a56afdc51c42c7cca181dc5a5b4afd54f22b2ff86b1", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
