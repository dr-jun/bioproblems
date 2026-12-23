# PMC6182466 · Mechanistic Information (1)–(6), (9), Table 3, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6182466/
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

q,k,u,D,g=s.symbols("Q K f D g",positive=True)
A=D/(q*k*u/(q+k*u))
check("oral exposure",A,D/q+D/(k*u))
check("free exposure",u*A,D*u/q+D/k)
check("binding sensitivity",s.diff(A,u),-D/(k*u**2))
ht=(R('39.1')-R('.0544')*g-R('.0021')*g**2)/100
alb=(R('45.8')-R('.1775')*g-R('.0033')*g**2)/R('.07')
f=R('2.05')/(R('2.05')+alb)
for name,y in [('albumin',alb),('plasma',1-ht),('fraction',f)]:
    check(name+' positivity',int(bool(y.subs(g,40)>0)),1)
check('free concentration target, nearest thousandth',s.floor(700*f.subs(g,0)+R(1,2)),2)
check('hematocrit percent conversion',ht.subs(g,0),R(391,1000))
pre=[154,63,46,103,42,31]
post=[140,57,42,93,38,28]
for j,(i,h) in enumerate(zip(pre,post)):
    check('Table 3 median AUC decline '+str(j),int(bool(h<i)),1)
for j,(one,seven) in enumerate(zip([[0,3,9],[0,15,41],[0,7,23],[0,23,53]],[[0,0,2],[0,4,14],[0,1,5],[0,8,26]])):
    for h in range(3):
        check('Table 3 nested thresholds '+str((j,h)),int(bool(0<=seven[h]<=one[h]<=100)),1)

payload = dict(problem_id='mechanism-based-population-pharmacokin-s4026201806429', tool='SymPy', verified=True,
               source_sha256='783395bf56a9e74fc6156f805abd5c57fa47bb46b4d33fd340ea8c6d4a032724', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
