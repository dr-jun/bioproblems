# PMC8142878 · Hypotheses (1a,b), (2), Control the Error Rate, Case 1 and Case 2, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC8142878/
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

a=s.Symbol('a',nonnegative=True)
for row in [(1-2*a,a,a,0),(1-a,0,0,a),(0,1-a,1-a,2*a-1)]:
    check('atom mass',sum(row),1)
    check('marginal A',row[1]+row[3],a)
    check('marginal B',row[2]+row[3],a)
check('independent union',1-(1-a)**2,2*a-a**2)
check('two independent trials',R(1,40)**2,R(1,1600))
check('perfectly dependent trial excess',R(1,40)-R(1,1600),R(39,1600))
check('bonferroni gap at 0.015',R(15,1000)-R(1,80),R(1,400))
check('joint uniform threshold, independent',R(60,1000)*R(26,1000),R(39,25000))
check('joint uniform threshold, shared',min(R(60,1000),R(26,1000)),R(26,1000))

payload = dict(problem_id='proof-concept-drug-selection-43441021002994', tool='SymPy', verified=True,
               source_sha256='1d23917ea757eeae0d55d1b4a239b25b4434d5a489814286a67fd4ab78beaa7c', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
