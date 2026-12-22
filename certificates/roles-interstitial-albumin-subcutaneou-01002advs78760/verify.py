# PMC13749016 · Eqs. (1)–(3), excluded volume and diffusion · https://pmc.ncbi.nlm.nih.gov/articles/PMC13749016/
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

h,r,g,F,f,x,y=s.symbols('h r g F f x y',positive=True)
A=lambda z:F/f*(1+z/r)**2
B=lambda z:s.pi*((r+z)/(g+2*r))**2
check("log partition vs log diffusion",A(h)/B(h),F*(g+2*r)**2/(s.pi*f*r**2))
check("radius inversion from two probes", (y*s.sqrt(A(x))-x*s.sqrt(A(y)))/(s.sqrt(A(y))-s.sqrt(A(x))),r)
check("spacing inversion",(r+x)*s.sqrt(s.pi/B(x))-2*r,g)
check("volume recovery",A(x)/(1+x/r)**2,F/f)
check("scale degeneracy",A(h).subs({F:2*F,f:2*f}),A(h))
check("nonnegative spacing bound",B(x).subs(g,0),s.pi*(r+x)**2/(4*r**2))

payload = dict(problem_id='roles-interstitial-albumin-subcutaneou-01002advs78760', tool='SymPy', verified=True,
               source_sha256='ef82a08ca7e0d6914b5957b4d4e07878d1a1093e9e5139a53c235e9734ded8de', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
