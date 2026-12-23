# PMC11194367 · Methods ICER, Results, Supplement eTables 2–4 (DataSheet1.PDF SHA256 b282ae0db88ec1d1aa19bdcfdef144ff046043798837be85b9e1927d8e87a39b) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11194367/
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

def asint(x):
    return int(bool(x))

# eTables 2-4, trial and two comparators. Costs, incremental effects, ICERs.
rows=[
('base H',368076,360968,340297,9,2,82501,1243868),
('base S',68079,67634,68081,9,2,5167,-84),
('scenario H',367501,360732,340534,9,2,78383,1151759),
('scenario S',69587,61546,69760,9,2,93104,-7398),
('5y H',302326,292512,273762,8,2,121414,1358186),
('5y S',58604,58153,58606,8,2,5580,-95),
('nonsquamous H',353964,353802,334486,13,6,1266,353952),
('nonsquamous S',68973,69579,70415,13,6,-4728,-26205),
('squamous H',398094,382560,359348,5,0,314248,27456782),
('squamous S',70408,69569,70415,5,0,16962,-4639)]
for tag,c,x,y,p,q,r,t in rows:
    for i,(gap,d,ratio) in enumerate([(c-x,p,r),(c-y,q,t)]):
        lab=tag+' '+str(i)
        delta={'scenario H 0':6770,'nonsquamous S 0':-607}.get(lab,gap)
        check(lab+' discrepancy',abs(gap-delta),asint(lab in ['scenario H 0','nonsquamous S 0']))
        check(lab+' decision including error',asint(1000*d-500>delta+R('.5') or (gap<0 and ratio<0)),asint(ratio<100000))
        check(lab+' effective range consistent',asint(abs(R(delta,ratio)-R(d,100))<=R('.005')+R(1,2*abs(ratio))),1)
    check(tag+' global optimum at benchmark',[0,1,2][max(range(3),key=lambda i:[-c,-1000*p-x,-1000*q-y][i])],2 if tag.endswith(' H') else 0)

payload = dict(problem_id='cost-effectiveness-durvalumab-plus-har20241256992', tool='SymPy', verified=True,
               source_sha256='1694e6cd8d8812ff790a8252c92ba5ab778efafea250b5ce7487bc05890bfc3c', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
