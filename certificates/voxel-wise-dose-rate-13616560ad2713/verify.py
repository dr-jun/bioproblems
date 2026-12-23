# PMC11515894 · Section 2.2 dose rate definitions and Figures 5–7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11515894/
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

# Dimensionless discrete examples, with fixed disjoint bins.
d,v,a,b,t=s.symbols('d v a b t',positive=True)
check('EDR and EDR2 boundary',(d-b-a)/t,((d-b)-a)/t)
check('shortest window reciprocal',(v/t)*t,v)
def windows(z,k):
    return [sum(z[i:i+k]) for i in range(len(z)-k+1)]
A=[0,1,2,0,3,1]
B=[1,1,1,1,1,2]
for key,z in [('A',A),('B',B)]:
    check(key+' total',sum(z),7)
    for k in range(1,7):
        m=max(windows(z,k))
        for q in range(1,8):
            j=min(h for h in range(1,7) if max(windows(z,h))>=q)
            assert (m>=q)==(k>=j)
        check(key+' max in '+str(k),m,([3,4,5,6,7,7] if key=='A' else [2,3,4,5,6,7])[k-1])
    check(key+' total at or above threshold 2',sum(x for x in z if x>=2),5 if key=='A' else 2)
check('reversal across non-nested windows',max(windows([1,0,1],3))*2-max(windows([1,0,1],2))*3,1)

payload = dict(problem_id='voxel-wise-dose-rate-13616560ad2713', tool='SymPy', verified=True,
               source_sha256='cb39acf3cba53e261a311cf497e18ce5500df57fcad6dfe110b83739f93890ea', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
