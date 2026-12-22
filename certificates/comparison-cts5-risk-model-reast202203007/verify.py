"""Independent mathematical checks. PMC8942860, Methods CTS5 equation and Table 2, compared with PMC6049399 combined model."""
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

n,x,h,t=s.symbols('n x h t')
def score(y):return Q(438,1000)*n+Q(988,1000)*(Q(93,1000)*y-Q(1,1000)*x**2+Q(375,1000)*h+Q(17,1000)*t)
patient={n:0,x:12,h:2,t:54}
same('linear term correction',score(x*x)-score(x),Q(988*93,10**6)*x*(x-1))
check('reference patient',Q(2605,1000)<score(x).subs(patient)<Q(2615,1000))
check('printed high class',score(x*x).subs(patient)>Q(386,100))
data=[(624,562,622,560),(699,689,695,682),(641,567,636,570),(578,553,573,557),(631,568,636,561),(634,669,632,668)]
for j,(a,b,c,d) in enumerate(data):
    check('ranking robust '+str(j),min((a-b)*(1 if j<5 else -1),(c-d)*(1 if j<5 else -1))>1)
same('late AUC crossover',63*(1-Q(63,98))-35*Q(63,98),0)
same('late concordance crossover',75*(1-Q(75,111))-36*Q(75,111),0)

report = dict(problem_id="comparison-cts5-risk-model-reast202203007", tool="sympy-"+s.__version__, verified=True,
              source_sha256="c20a0dc7f2a54cebed7b522cc3d77232f9e0f4268600a552c037dea274915a4c", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
