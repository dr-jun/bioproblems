# PMC5080650 · Methods and results, Figs. 4–5, Supplementary PSP4-5-544-s006 panels a,b gates 1–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5080650/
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

g,k,y,t=s.symbols('g K y t',positive=True)
f=g*(1+k)*y/(y+k)
check('saturation',f.subs(y,1),g)
check('baseline',f.subs(y,0))
check('inhibiting branch',(-f).subs(y,1),-g)
check('gradient',f.diff(y),g*k*(1+k)/(y+k)**2)
check('inverse',f.subs(y,t*k/(g*(1+k)-t)),t)
check('ratio-of-means contrast',(R(1,2)+0)/(R(1,2)+1),R(1,3))
check('mean-of-ratios contrast',(R(1,2)/R(1,2)+0)/2,R(1,2))
# Opposite conclusion at the half threshold even for strictly positive baselines.
check('mean-of-individual-ratios',(1+R(1,10))/2,R(11,20))
check('pooled ratio with same observations',(R(2,5)+R(1,10))/(R(2,5)+1),R(5,14))

payload = dict(problem_id='systematic-quantitative-logic-model-01002psp412104', tool='SymPy', verified=True,
               source_sha256='1a7ae414b86d71da207359b3bf1bd362ca5455909b1a763cdfdcc82d51a9f103', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
