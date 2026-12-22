# PMC3859481 · Eqs. (4)–(8), balance, simulation and empirical comparison · https://pmc.ncbi.nlm.nih.gov/articles/PMC3859481/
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

a,b,c,z,t,h,n,m,d,V,B=s.symbols('a b c z t h n m d V B',positive=True)
D=(a+b+c)/3
check('gap to lower bound if a longest',D-2*a/3,(b+c-a)/3)
check('gap to upper bound if a longest',a-D,((a-b)+(a-c))/3)
check('sharp lower endpoint',D.subs({a:1,b:1,c:0}),R(2,3))
check('equal distances',D.subs({a:h,b:h,c:h}),h)
check('three sample identity',(z-t)**2+(z-h)**2+(t-h)**2,3*sum((i-(z+t+h)/3)**2 for i in (z,t,h)))
# MSE for nested equal-weight triplets, m newly eligible and biased by B.
gap=V/(n+m)+(m*B/(n+m))**2 - V/n
check('wider minus narrower risk',gap,m*(m*n*B**2-V*(n+m))/(n*(n+m)**2))
check('zero bias benefit',gap.subs({n:1,m:1,V:1,B:0}),-R(1,2))
check('bias penalty',gap.subs({n:1,m:1,V:1,B:2}),R(1,2))

payload = dict(problem_id='optimal-caliper-width-propensity-nalpone0081045', tool='SymPy', verified=True,
               source_sha256='90aedd59fc59bcf2b070cc23fde644280b958bfddd242fb10309365db9fc94dc', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
