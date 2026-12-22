"""Independent mathematical checks. PMC9182147, Section 2.4, noncompartmental F equation, Table 5 and Discussion."""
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

A=Q('318.25')
T=Q('284.91')
for d,v,m in [('2.5','484.47',82113),('5','771.31',103152),('10','1298.92',122506)]:
    f=100*Q(d)*A/(20*Q(v))
    check('mean-based percent '+d,abs(10000*f-m)<Q(1,2))
    check('rounding excludes 10.26 '+d,abs(f-Q('10.26'))>Q(1,25))
    check('interval '+d,100*Q(d)*(A+Q('.005'))/(20*(Q(v)-Q('.005')))<Q('10.255') or 100*Q(d)*(A-Q('.005'))/(20*(Q(v)+Q('.005')))>Q('10.265'))
check('aggregate oral time fraction',T/A<Q(9,10))
check('robust after rounding',T+Q('.005')<Q(9,10)*(A-Q('.005')))
check('all individual ratios impossible',Q(8,7)*Q('.005')*Q('.10')<Q('.085')**2)
same('ratio of means example',Q(2+2,1+3),1)
same('mean of ratios example',(Q(2,1)+Q(2,3))/2,Q(4,3))

report = dict(problem_id="preclinical-pharmacokinetics-bioavailability-ecules27113570", tool="sympy-"+s.__version__, verified=True,
              source_sha256="71daaa363b403802db55b08e5b709d8af5359f36cd07ce504a9fe980d035722b", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
