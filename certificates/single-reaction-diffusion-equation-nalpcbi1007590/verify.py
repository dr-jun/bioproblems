# PMC6961880 · Eq. 1, Methods mast-cell release, quantitative analysis Eqs. 2–5 and S2 Fig · https://pmc.ncbi.nlm.nih.gov/articles/PMC6961880/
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

D,M,r,t,u,g,E=s.symbols('D M r t threshold gamma E',positive=True)
H=M/(4*s.pi*D*t)*s.exp(-r**2/(4*D*t))
check('radial heat equation',s.diff(H,t)-D*(s.diff(H,r,2)+s.diff(H,r)/r))
check('total mass',s.integrate(H*2*s.pi*r,(r,0,s.oo)),M)
A=M/(4*s.pi*D*u)
S=4*D*t*s.log(A/t)
check('level',s.simplify(H.subs(r**2,S)),u)
check('radius sq slope',S.diff(t),4*D*(s.log(A/t)-1))
check('radius sq curvature',S.diff(t,2),-4*D/t)
check('maximum',S.subs(t,A/s.E),M/(s.pi*u*s.E))
check('depletion flux',-s.diff(E-g*t,t),g)
check('at depletion', (E-g*t).subs(t,E/g))
check('wrong finite ratio at t half', (1-R(1,2))/R(1,4),2)

payload = dict(problem_id='single-reaction-diffusion-equation-nalpcbi1007590', tool='SymPy', verified=True,
               source_sha256='be4acbaa75a594a4a983b34213b6e2fcb0f0c49b63cca7a872607e8bb6065b70', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
