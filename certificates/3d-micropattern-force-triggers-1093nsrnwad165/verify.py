# PMC10347367 · Fig. 3a–e and preceding F-actin orientation order formula · https://pmc.ncbi.nlm.nih.gov/articles/PMC10347367/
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

a,b=s.symbols('a b',real=True)
def trig(label,e):
    check(label,s.trigsimp(e,method='fu'))
trig('literal formula',s.sin(2*a)**2+s.cos(2*a)**2-1)
trig('axis invariant',s.cos(2*(a+s.pi))-s.cos(2*a))
trig('deficit',1-((s.cos(2*a)+s.cos(2*b))**2+(s.sin(2*a)+s.sin(2*b))**2)/4-s.sin(a-b)**2)
for j,ang in enumerate([[0,s.pi/2],[0,s.pi],[0,s.pi/3,2*s.pi/3],[0,s.pi/4]]):
    check('sample '+str(j),sum(s.cos(2*v) for v in ang)**2+sum(s.sin(2*v) for v in ang)**2,[0,4,0,2][j])

payload = dict(problem_id='3d-micropattern-force-triggers-1093nsrnwad165', tool='SymPy', verified=True,
               source_sha256='f0545fcc072c42a8ecf87bd79703aec64e5542d856f5e87f3b78f15e3c4792b3', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
