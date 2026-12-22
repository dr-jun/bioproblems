# PMC4683072 · Eqs. (1)–(5), Tables 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4683072/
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

for name,el,vdw,sa,gb,ent,pol,np,bind in [('S',-15417,-4643,-641,16717,1507,1300,-5284,-2477),('R',-18930,-4416,-653,20377,2162,1447,-5069,-1460)]:
    check(name+' polar',R(el+gb,100),R(pol,100))
    check(name+' nonpolar',R(vdw+sa,100),R(np,100))
    check(name+' total',R(el+vdw+sa+gb+ent,100),R(bind,100))
check('S minus R',R(-2477+1460,100),-R(1017,100))
check('entropy share',R(2162-1507,1017),R(655,1017))
check('largest adverse deviation',R(5,100)-R(1017,100),-R(1012,100))

payload = dict(problem_id='influence-chirality-crizotinib-its-nalpone0145219', tool='SymPy', verified=True,
               source_sha256='8caa53068a57f4a3a16217d2a639c10b3e0b4f1f8955276465eba466833ef62a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
