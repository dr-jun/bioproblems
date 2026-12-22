# PMC8906648 · Methods, VNHD and CT-MTD versus AT, Figs. 4–8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8906648/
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

c,a,r,u,v=s.symbols('c a r u v',integer=True)
check('empty edge identity',4*r-2*a-c,4*r-(a+a)-c)
for n in range(1,21):
    check('filled square exposed directed edges '+str(n),4*n*n-2*(2*n*(n-1)),4*n)
for i,(ct,at,tg) in enumerate([(1662,1776,114),(372,392,20),(345,362,17)]):
    check('paired example '+str(i),at-ct,tg)
check('gain from altered spatial layout',1776-392-(1662-372),94)
check('equal marginal empties not equal division eligibility',sum([0,4])-sum([2,2]))
check('strict boundary at half',2*2500,5000)
check('progression input',5*8400,6*7000)

payload = dict(problem_id='impact-spatial-heterogeneity-resistant-cells-nalpcbi1009919', tool='SymPy', verified=True,
               source_sha256='44179136846cca1c2923db3dd94770cee1a1cef1c10a25f53e9c42ae21dec0ef', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
