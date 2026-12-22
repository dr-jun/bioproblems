# PMC10321541 · STAR Methods, HES7 protein half-life, HES7 intron delay assay, Simulations of HES7 oscillations · https://pmc.ncbi.nlm.nih.gov/articles/PMC10321541/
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

a,b,r,t,x,y=s.symbols('a b r t x y',positive=True)
f=lambda j:a*x*r**j+b*y*t**j
check('three observations',f(0)*f(2)-f(1)**2,a*b*x*y*(r-t)**2)
check('successive ratios',f(2)/f(1)-f(1)/f(0),a*b*x*y*(r-t)**2/(f(0)*f(1)))
check('tail ratio bias',r-f(1)/f(0),b*y*(r-t)/f(0))
k,h=s.symbols('k h',positive=True)
check('log2 slope',s.diff(s.expand_log(s.log(a*s.exp(-k*h)),force=True)/s.log(2),h),-k/s.log(2))
check('half life',s.exp(-k*s.log(2)/k),R(1,2))
for i,rate in enumerate([R(44,1000),R(175,10000)]):
 for j,delay in enumerate([R(367,10),R(298,10)]):
    check(f'delay product {i}{j}',rate/a*delay*a,rate*delay)

payload = dict(problem_id='stem-zoo-uncovers-intracellular-jstem202305014', tool='SymPy', verified=True,
               source_sha256='8ba021db129120f7765285cc3d3d36cf1b600d7e22a7bec7e5bfb157dfe15719', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
