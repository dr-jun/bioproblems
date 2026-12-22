# PMC5643269 · Fig. 1, Tables 2–3 and ROC thresholds · https://pmc.ncbi.nlm.nih.gov/articles/PMC5643269/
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

def matches(n,v):
    return [i for i in range(n+1) if abs(2000*i-2*v*n)<n]
for label,cr,nc,se,sp,lo,hi in [('all',81,46,565,852,26,69),('right',48,28,500,896,14,43),('medial',14,13,846,786,11,11),('A',56,30,800,696,24,39),('A-right',33,18,611,848,11,28),('A-medial',9,9,889,778,8,7)]:
    assert matches(nc,se)==[lo] and matches(cr,sp)==[hi]
    check(label+' nonresponse',matches(nc,se)[0],lo)
    check(label+' response',matches(cr,sp)[0],hi)
    check(label+' gradient',s.sign(hi*lo-(cr-hi)*(nc-lo)),1)
    if label!='A-medial':
        check(label+' reverse excluded',len(matches(cr,se))*len(matches(nc,sp)),0)
a,b,c,d=s.symbols('a b c d',positive=True)
check('slope sign',(a/(a+b)-c/(c+d))*(a+b)*(c+d),a*d-b*c)

payload = dict(problem_id='evaluation-relationship-hepatocellular-carci-8wjgv23i356437', tool='SymPy', verified=True,
               source_sha256='f3e9e6507d148f4d6e69d7164c917ef2e6ef4845eec8d70c913b81d7a789b75e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
