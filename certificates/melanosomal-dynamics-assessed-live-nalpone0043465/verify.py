# PMC3425493 · Melanosomal Dynamics and Mean Square Displacement Analysis, e002–e004, Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3425493/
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

x,y,a,b,t,u,v,d=s.symbols("x y a b t u v d")
def msd(z,n):
    return sum((i-j).dot(i-j) for i,j in zip(z,z[n:]))/(len(z)-n)
z=[s.Matrix([i*x,i*y]) for i in range(11)]
for n in range(1,11):
    check("ten fitted lags, translated "+str(n),msd([v1+s.Matrix([a,b]) for v1 in z],n),n**2*(x**2+y**2))
check("e002 position reading, two stationary points",2*s.sqrt(3**2+4**2),10)
check("stationary MSD",msd([s.Matrix([3,4])]*2,1))
def fit(r):return 4*d*r+(v*r)**2
check("recover squared speed",(fit(u)/u-fit(t)/t)/(u-t),v**2)
check("recover diffusivity",(u*fit(t)/t-t*fit(u)/u)/(4*(u-t)),d)
check("design determinant",s.det(s.Matrix([[4*t,t**2],[4*u,u**2]])),4*t*u*(u-t))
check("curvature",s.diff(fit(t),t,2),2*v**2)

payload = dict(problem_id='melanosomal-dynamics-assessed-live-nalpone0043465', tool='SymPy', verified=True,
               source_sha256='e18026d5efb1b91e56f729a1c94ac88f0749493cc6df6bcecb1beb348ee2df67', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
