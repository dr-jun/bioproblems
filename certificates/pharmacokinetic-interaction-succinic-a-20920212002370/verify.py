# PMC8635542 · Table 1 and metabolic stability half-life and intrinsic clearance formulas · https://pmc.ncbi.nlm.nih.gov/articles/PMC8635542/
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

x,y,K=s.symbols('x y K',positive=True)
check('reciprocal slope',K/x-K/y,K*(y-x)/(x*y))
check('exposure ratio',R('5328.71')/R('3340.23'),R(532871,334023))
check('clearance ratio',R('3.46')/R('6.91'),R(346,691))
for label,h,c,u,v in [('A','23.32','59.43','3.46','6.12'),('B','27.35','50.68','2.15','5.64')]:
 h,c,u,v=map(R,(h,c,u,v));e=R('.005')
 low=(h-e)*(c-e)-R(2,3)*(u+e)*(v+e)
 high=(h+e)*(c+e)
 l=(h-e-R('.58')*(u+e))**2-(u+e)**2
 r=(h+e+R('.58')*(u+e))**2
 check('Cauchy positive '+label,s.sign(low),1)
 check('pair product positive '+label,s.sign(l),1)
 if label=='A':check('impossible small SD',s.sign(low*(u-e)-r*(v+e)),1)
 else:check('impossible large SD',s.sign(l*(v-e)-high*(u+e)),1)
check('safe square root bound',s.sign(R('.58')**2-R(1,3)),1)
a,b,c=s.symbols('a b c')
check('three pair identity',(a-b)**2+(a-c)**2+(b-c)**2,3*(a*a+b*b+c*c)-(a+b+c)**2)
check('pair product',a*b,((a+b)/2)**2-((a-b)/2)**2)

payload = dict(problem_id='pharmacokinetic-interaction-succinic-a-20920212002370', tool='SymPy', verified=True,
               source_sha256='27c2eb48b9e823e15331424b1204eb7f85d93c34e56e5afe6cd4bf205ac58fc4', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
