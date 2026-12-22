# PMC5433019 · Fig. 3, Tables 1–2, 6–7, Eqs. 1–8, Results and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC5433019/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

# Tenths of the mass-flow unit, Tables 6 and 7. Last position is selective.
A=[[0,98,0,0,0,0,0,0,0,0,0,0,0,0,0,132],[0,0,46,0,0,0,0,104,0,1,0,0,0,0,0,0],[92,34,3,131,104,65,130,3,126,128,106,129,0,132,73,0]]
B=[[75,132,132,0,0,0,0,0,0,0,0,0,0,0,0,132],[0,0,0,56,0,0,0,0,25,1,0,0,0,0,0,0],[16,0,0,73,121,70,18,59,86,112,96,16,128,131,130,0]]
for name,tab,ix in [('A',A,[[1],[2,7,9]]),('B',B,[[0,1,2],[3,8,9]])]:
 for a,vec in enumerate(tab):
  check(name+' above '+str(a),sum(vec[5*(a+1):15]))
  check(name+' direct '+str(a),vec[15],132 if a==0 else 0)
  if a<2:
   check(name+' support '+str(a),sum(2**j for j,z in enumerate(vec[:15]) if z>0),sum(2**j for j in ix[a]))
 check(name+' small OA percentage',s.floor(1000*R(tab[1][9],132)+R(1,2)),8)
check('FA positive count',sum(z>0 for V in (A,B) for z in V[2][:15]),27)
check('OA support count',sum(z>0 for V in (A,B) for z in V[1][:15]),6)
check('direct exception count',sum(V[0][15]>0 for V in (A,B)),2)

payload = dict(problem_id='computational-fluid-dynamics-intra-arterial-s1293801703485', tool='SymPy', verified=True,
               source_sha256='296cbd47017edc4b139880c4b4d921ec29b673a38817ac7b6de390d11172c66b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
