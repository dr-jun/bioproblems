# PMC8687374 · Sections 2–4, Eqs. 2–11, 14–19, 24–26 and simulation · https://pmc.ncbi.nlm.nih.gov/articles/PMC8687374/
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

x,sig,b,t,a,c,u=s.symbols('x sigma beta t alpha c u',positive=True)
V=sig**2*(1-s.exp(-2*b*t))/(2*b)
check('variance flow',V.diff(t),sig**2-2*b*V)
check('variance initial',V.subs(t,0))
check('variance no feedback',s.limit(V,b,0),sig**2*t)
check('log generator',(a*x-b*x*s.log(x)-u*x)/x-sig**2*x**2/(2*x**2),a-u-b*s.log(x)-sig**2/2)
Y=s.Function('Y')(x)
check('diffusion remainder',sig**2*((x**2*Y).diff(x,2)-x**2*Y.diff(x,2))/2,sig**2*(Y+2*x*Y.diff(x)))
g=x*(1-x)**2
check('scaled energy',s.integrate(-x*x*g.diff(x,2)*g,(x,0,1)),R(1,105))
check('gradient norm',s.integrate(g.diff(x)**2,(x,0,1)),R(2,15))
check('ratio',sig**2*c/210/(2/(15*c)),sig**2*c**2/28)
check('no uniform lower bound',s.limit(sig**2*c**2/28,c,0))
check('boundary loss',s.integrate((x*x*(1-x)*x).diff(x,2),(x,0,1)),-1)

payload = dict(problem_id='adaptive-non-linear-control-cancer-ietsyb20170032', tool='SymPy', verified=True,
               source_sha256='c7f4c67fe01ba32d35f2f3354fc724506d3d69ca081748d3da26066f12528144', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
