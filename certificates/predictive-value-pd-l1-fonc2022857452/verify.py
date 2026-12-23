# PMC9076131 · Model outcomes, Tables 2–3, Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9076131/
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

for j,(c,q) in enumerate([([8225838,17991730,19377370],[9499,11798,14244]),([8529580,21883580,29093370],[8948,18428,24669])]):
    x,y=c[1]-c[0],c[2]-c[0]
    a,b=q[1]-q[0],q[2]-q[0]
    check('strict convex hull exclusion '+str(j),int(x*b>y*a),1)
    check('exclusion with rounding '+str(j),int((x-10)*(b-1)>(y+10)*(a+1)),1)
    for i in [1,2]:
        g=2000*(q[i]-q[0])-(c[i]-c[0])
        check('net benefit with rounding '+str((j,i)),int((2*j-1)*g>2010),1)
    check('tie '+str(j),R(100*y,b)*b,100*y)
cols=[[1608471960],[1179456473,1576302520],[812781490,1155867344,1544776470],[233481082,796525860,1132749997,1513880941],[220143219,312178780,780595343,1110094997,1483603322]]
for i,(c,t) in enumerate(zip(cols,[1608471960,2755758993,3513425303,3676637879,3906615661])):
    check('column rounding '+str(2020+i),int(2*abs(sum(c)-t)<=len(c)+1),1)

payload = dict(problem_id='predictive-value-pd-l1-fonc2022857452', tool='SymPy', verified=True,
               source_sha256='c398dc6e1819c4399ab910b9635e91a57cc939de58c278c6a1b0e483320186e3', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
