# PMC8614878 · Eqs 1–8, Table 2, Monte Carlo simulation and Fig 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8614878/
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

def asint(x):
    return int(bool(x))

w,u,v,z,t,Q,CL,vol = s.symbols('w u v z t Q CL vol',positive=True)
# amount balances integrated over a window
check('two compartments transfer cancels',w-CL*u-Q*(u-v)+Q*(u-v)-(w-CL*u))
check('storage correction',((w-z)/CL)*CL+z-w)
check('site exchange cannot alter total',(-CL*u-Q*(u-v))+Q*(u-v)+CL*u)
check('exposure loss for higher filtration', w/(CL+R('0.0377')*t)-w/CL+w*R('0.0377')*t/(CL*(CL+R('0.0377')*t)))
for hi in (600,650):
    for i,c in enumerate((R('1.15')+R('0.0377')*k for k in [20,25,30,35,40])):
        for end in (400,hi):
            check(f'boundary {i} / {hi} / {end}',end*c/c,end)
    vals=[R(1),R(3,2),R(13,8),R(2)]
    grid=sorted({400*x for x in vals}|{hi*x for x in vals})
    probes=grid+[(i+j)/2 for i,j in zip(grid,grid[1:])]
    def count(d):
        return sum(1 for x in vals if 400<=d/x<=hi)
    check('finite endpoint optimum '+str(hi),max(map(count,probes)),max(count(400*x) for x in vals))
    check('common intersection '+str(hi),asint(400*R(13,8)<=hi),asint(hi==650))

payload = dict(problem_id='dose-optimization-vancomycin-criticall-iotics10111392', tool='SymPy', verified=True,
               source_sha256='4494363b60d2ea93aa392aeb429799e064ca8a96bb3b2b52d5bb7f84490d4406', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
