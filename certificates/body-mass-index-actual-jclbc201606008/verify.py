# PMC5801768 · Methods (BSA and dose reduction), Tables 2–3, Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5801768/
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

for n,reported,cell in [(65,241,12),(77,213,16)]:
    hits=[]
    for a in range(51):
        odds=R((2*n-2*a+1)*(101-2*a),(2*a+1)*(243-2*n+2*a))
        if 2*reported-1 <= 200*odds < 2*reported+1: hits.append(a)
    assert hits==[cell]
    check('unique reduced complete response '+str(n),hits[0],cell)
    check('other complete responses '+str(n),50-cell,38 if n==65 else 34)
check('taxane crude difference',R(50,112)-R(15,59),R(1270,6608))
check('any crude difference',R(57,112)-R(20,59),R(1123,6608))
check('same deviation',abs(110-100),abs(90-100))
check('corrected positive part',max(0,100-110),0)
p,a,b=s.symbols('p a b',positive=True)
ell=(a+R(1,2))*s.log(p)+(b+R(1,2))*s.log(1-p)
check('penalized stationary',s.diff(ell,p).subs(p,(a+R(1,2))/(a+b+1)),0)

payload = dict(problem_id='body-mass-index-actual-jclbc201606008', tool='SymPy', verified=True,
               source_sha256='6bf735787a5d476e560c3d0262de59a102063996e10a1f1672b4a0fc16012f09', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
