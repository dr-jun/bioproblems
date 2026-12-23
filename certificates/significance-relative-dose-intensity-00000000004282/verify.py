# PMC5265784 · Methods on RDI and OS, Results Figure 2 and timing strata · https://pmc.ncbi.nlm.nih.gov/articles/PMC5265784/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, expected=0):
    difference = s.factor(value - expected)
    if difference != 0:
        raise AssertionError((name, difference))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

# Group order: complete/early, complete/late, incomplete/early, incomplete/late.
A,B,C,D=53,26,37,18
check("group count",A+B+C+D,134)
check("completion count",A+B,79)
check("timing odds ratio",R(A*D,B*C),R(477,481))
check("difference of completion fractions",R(A,A+C)-R(B,B+D),-R(1,495))
# Fixed marginal distribution under random assignment of labels, not treatment.
weights={i:s.binomial(79,i)*s.binomial(55,90-i) for i in range(35,80)}
check("Vandermonde",sum(weights.values()),s.binomial(134,90))
check("two-sided conditional tail",sum(v for v in weights.values() if v<=weights[A]),s.binomial(134,90))
for name,early,late in [('complete',458,438),('incomplete',258,297)]:
    check(name+' month contrast',R(early-late,10),2 if early==458 else -R('3.9'))
check('effect reversal mixing weight',R(39,59)*2-(1-R(39,59))*R('3.9'))
w=s.symbols('w')
check('cumulative fractions and duration',s.cancel((w/2)/(w/4)),2)

payload = dict(problem_id='significance-relative-dose-intensity-00000000004282', tool='SymPy', verified=True,
               source_sha256='bd9ee24c5262a38a11895ff0fc68462b9a4765b4c51ceb0d1993769b74fd5f0b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
