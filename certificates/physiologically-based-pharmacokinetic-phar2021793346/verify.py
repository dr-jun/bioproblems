# PMC8807508 · Eqs. (1)–(9), Tables 4–6 and Fig. 6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8807508/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

M=[(['8.1', '298.3', '4.4'], ['7.8', '341.4', '5.0']), (['7.2', '264.1', '4.9'], ['7.6', '272.0', '3.0']), (['7.0', '217.8', '4.0'], ['5.4', '236.7', '7.0']), (['13.4', '426.2', '4.3'], ['13.2', '436.9', '6.0']), (['17.2', '710.3', '3.9'], ['17.5', '711.5', '7.0']), (['14.5', '651.7', '4.2'], ['16.7', '629.2', '5.0']), (['14.0', '436.5', '4.0'], ['11.2', '460.3', '4.8']), (['21.0', '653.1', '4.0'], ['19.0', '755.1', '6.2']), (['24.8', '423.1', '3.7'], ['19.7', '388.6', '6.2']), (['92.2', '1731', '3.0'], ['115.6', '2220', '4.0'])]
for j in range(3):
    F=s.prod(max(R(a[j])/R(b[j]),R(b[j])/R(a[j])) for a,b in M)
    v=[1139,1087,1447][j]
    check('GMFE displayed coordinates '+str(j),int(bool(R(v,1000)**10 <= F < R(v+1,1000)**10)),1)
base=[351,6535,327,153]
rows=[[305,5629,325,178],[275,5112,331,196],[258,4765,336,210]]
for i,row in enumerate(rows):
 for j,(a,b) in enumerate(zip(row,base)):
    lo=R(2*a-1,2*b+1)
    hi=R(2*a+1,2*b-1)
    if j<3: check(f'28 percent bound {i} {j}',int(bool(lo>R(72,100)) and bool(hi<R(128,100))),1)
    else: check('clearance rises '+str(i),int(bool(lo>1)),1)
check('first AUC displayed',100*(R(5629,6535)-1),-R(18120,1307))
check('first half life falls',100*(R(325,327)-1),-R(200,327))
check('late trough separate',100*(R(162,226)-1),-R(3200,113))

payload = dict(problem_id='physiologically-based-pharmacokinetic-phar2021793346', tool='SymPy', verified=True,
               source_sha256='c5889b36799a043d1531a266d0995476fdf597686709aeace3912a88022ebe3f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
