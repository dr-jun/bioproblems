# PMC10903964 · Eqs. (1)–(3), (6)–(10), (16), (20), Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10903964/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

n,f,r,d,g,l=s.symbols('n f r d g l')
check('fraction difference',(f-d+g-l)/(n-r)-f/n,(r*f+n*(g-l-d))/(n*(n-r)))
check('zero base absolute change',((f+g)/(n-r)-f/n).subs(f,0),g/(n-r))
check('fewer perfused despite rise',R(3,5)-R(4,8),R(1,10))
check('unchanged absolute count',R(3,4)-R(3,5),R(3,20))
check('tie',R(3,6)-R(4,8))
check('edge-count balance',(g-n+f)/f,g/f-n/f+1)
check('diameter scaling', (l/(2*d)**4)/(l/d**4),R(1,16))
# A Kirchhoff network with one common inlet and two parallel outlets.
for m in (2,1):
 p=s.solve(1-d-m*d,d)[0]
 check('node balance '+str(m),1-p-m*p)
 check('perfusion count '+str(m),int(bool(1-p>=R(2,5)))+m*int(bool(p>=R(2,5))),1 if m==2 else 2)

payload = dict(problem_id='enhanced-perfusion-following-exposure-nalpcbi1011252', tool='SymPy', verified=True,
               source_sha256='73d67b1a8feb1785b92fb3bf84f06305caf5a2f76efab284165a220929ec8d3b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
