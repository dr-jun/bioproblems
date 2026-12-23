# PMC12375827 · Cost inputs, Table 2, Section 3.3, Fig. 4, Supplementary Table S5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12375827/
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

grid=[[49212342, 28535342, 99890787, 96823230], [44180568, 25649316, 89318735, 86696777], [39148794, 22763291, 78746682, 76322083], [34117020, 19877266, 68174630, 66443834], [29085246, 16991240, 57602578, 56317419], [24053472, 14105215, 47030525, 46190966], [19021698, 11219189, 36458473, 36064513], [13989924, 8333164, 25886420, 25938061], [8958150, 5447138, 15314368, 15811608], [6442263, 4004126, 10028342, 10748381]]
base=[54244116,31421367,110462840,106949682]
for j,(w,c,q) in enumerate([(37663,7462178,14),(49261,4401483,14),(229044,16016986,14),(112250,16363109,15)]):
    check('base '+str(j),int(c-1>w*(q+1)),1)
    v=base[j]
    for i,row in enumerate(grid):
        check('step '+str((i,j)),int(row[j]<v),1)
        check('decision '+str((i,j)),int(row[j]<100*w),int(i>=[10,9,8,9][j]))
        v=row[j]
check('Swiss second difference in cents',grid[1][3]+grid[3][3]-2*grid[2][3],496445)

payload = dict(problem_id='multinational-cost-effectiveness-pembr-ubh20251597550', tool='SymPy', verified=True,
               source_sha256='70b0887a9c9d87ca0e2b431034a5f6fd09a64a7881ba3f4491213ca51f04f597', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
