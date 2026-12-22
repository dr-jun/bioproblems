"""Independent mathematical checks. PMC12960310, Eq. 1, Table 2, Covariate Model, supplementary Tables S2–S3."""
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

G,A=s.symbols('G A',positive=True)
C=Q('11.8')*(G/76)**Q('.80')*(A/4)**Q('.69')
same('reference clearance',C.subs({G:76,A:4}),Q('11.8'))
same('GFR elasticity',G*s.diff(C,G)/C,Q(4,5))
same('albumin elasticity',A*s.diff(C,A)/C,Q(69,100))
# S2 columns OFV, AIC, BIC, models 6–8.
scores=[list(map(Q,row.split())) for row in ['-22.1 765.8 798.1','-44.2 743.7 775.9','-61.2 726.7 759.1']]
check('S2 renal candidate ranking at one decimal accuracy',all(a-b>Q(1,10) and b-c>Q(1,10) for a,b,c in zip(*scores)))
same('S2 signed change adding albumin',Q('-82.3')-Q('-61.2'),-Q('21.1'))
# S3 log concentration errors (absolute MPE, then RMSE).
check('PRED strict improvement vs creatinine eGFR with rounding',Q('.67')+Q('.01')<Q('.75') and Q('.002')+Q('.001')<Q('.012'))
check('IPRED precision cannot order the rounded tie',round(Q('.389'),2)==round(Q('.391'),2))
same('absolute IIV change in percentage points',Q('28.5')-17,Q('11.5'))
same('relative IIV change',1-17/Q('28.5'),Q(23,57))
x,y,t=s.symbols('x y t')
same('paired squared error', (x-t)**2-(y-t)**2,(x-y)*(x+y-2*t))

report = dict(problem_id="use-cystatin-based-gfr-40262026016184", tool="sympy-"+s.__version__, verified=True,
              source_sha256="a0de49176048e68b7385438a46645f8e8899df2adfac0f5981d796c8ba280279", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
