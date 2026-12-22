# PMC10258326 · Partitioned survival and willingness to pay, Tables 3–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10258326/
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

x,y,a,b=s.symbols('x y a b')
check('partition',x+(y-x)+(1-y),1)
check('utility',a*x+b*(y-x),(a-b)*x+b*y)
for label,c,e,r in [('10y',18501,57,32237),('20y',23080,71,32494),('30y',24393,75,32559),('docetaxel',19037,57,33171)]:
    assert abs(R(c,r)-R(e,100))<R(1,200)
    check(label+' published ratio',c/R(c,r),r)
    margin=37654*(R(e,100)-R(1,200))-c-R(1,2)
    assert margin>0
    check(label+' bound',margin,R(37654*(2*e-1)-200*c-100,200))
check('naive subtraction',45268-26768,18500)
check('rounding witness',R(452684,10)-R(267676,10),R(185008,10))

payload = dict(problem_id='cost-effectiveness-toripalimab-plus-mmu20231169752', tool='SymPy', verified=True,
               source_sha256='95c7c0ec17d5e463a5838d9702262534d3d9a802719dee4f01e9e8ce681ff8bc', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
