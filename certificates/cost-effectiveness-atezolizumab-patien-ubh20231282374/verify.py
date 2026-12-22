# PMC10570614 · Methods (utility by age and sex), Tables 1–3, Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10570614/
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

a,m,h=s.symbols('a m h')
U=R(951,1000)+R(212,10000)*m-R(259,10**6)*a-R(32,10**6)*a*a
check('age effect',s.expand(U.subs(a,a+h)-U),-h*(259+64*a+32*h)/10**6)
check('sex term',U.subs(m,1)-U.subs(m,0),R(212,10000))
for label,c,e,i in [('OS',26206,28,94873),('PFS',29884,14,213196)]:
    assert abs(R(c,i)-R(e,100))<R(1,200)
    check(label+' ratio',c/R(c,i),i)
    check(label+' best rounded net',50000*R(e*2+1,200)-(c-R(1,2)),R(-23911,2) if label=='OS' else R(-45267,2))
check('table slope',R(50391-47624,100),R(2767,100))
check('threshold interpolation',2100+R(50000-47624,2767)*100,R(6048300,2767))
check('price inconsistency',50391-50000,391)

payload = dict(problem_id='cost-effectiveness-atezolizumab-patien-ubh20231282374', tool='SymPy', verified=True,
               source_sha256='f41124a850bfff41eaed923fc510105b59b0005e505907e33f65eb76631d9c0e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
