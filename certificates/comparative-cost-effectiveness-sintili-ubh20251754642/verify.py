# PMC12848809 · Methods, Basic analysis Table 3, Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12848809/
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

a,b=R(12269,195661),R(22243,164983)
W=s.Symbol('w')
for i,(x,c,r) in enumerate([(a,12269,195661),(b,22243,164983)]):
    check('quoted ratio '+str(i),c/x,r)
    check('rounded increment '+str(i),s.floor(10*x+R(1,2)),1)
    check('rounded total '+str(i),s.floor(10*(R(27,25)+x)+R(1,2)),11+i)
    check('positive net gain '+str(i),int(bool(287247*x>c)),1)
check('extended dominance',int(bool(12269*b>22243*a)),1)
check('mix saving',s.factor(12269-22243*a/b),R(12269*(195661-164983),195661))
check('reported frontier',W*b-22243,b*(W-164983))
check('no intermediate winner at frontier',int(bool(164983*a<12269)),1)
check('literal output alternative',R(22243,1)/R(1,10),222430)
check('rounding-only alternative',int(bool(287247*R(2,100)<22243)),1)
check('ratio rounding disjoint',int(bool(164983+R(1,2)<195661-R(1,2))),1)

payload = dict(problem_id='comparative-cost-effectiveness-sintili-ubh20251754642', tool='SymPy', verified=True,
               source_sha256='c136908057fba099dc4f7367d48df494f347ec9fc67feb1c71261d09d5f7711a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
