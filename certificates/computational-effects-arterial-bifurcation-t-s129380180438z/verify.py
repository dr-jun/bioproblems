# PMC5771102 · Fig. 1a, Eqs. (1)–(6), bifurcation geometry and phase change · https://pmc.ncbi.nlm.nih.gov/articles/PMC5771102/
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

x,d,q,f,u,L,k=s.symbols('x d q f u L k',positive=True)
cap=q/d+f+(u-f)*x/d
heat=q*x/d+f*x+(u-f)*x*x/(2*d)
check("capacity primitive",s.diff(heat,x),cap)
check("latent and sensible terms",s.integrate(cap,(x,0,d)),q+d*(f+u)/2)
check("nominal enthalpy jump",heat.subs({x:7,d:7,q:250,f:R(18,10),u:R(36,10)}),R(2689,10))
check("conductivity endpoint",(2+(R(1,2)-2)*x/7).subs(x,7),R(1,2))
ratio=2**(-R(1,3))
check("diameter cube",2*ratio**3,1)
check("combined area factor cubed",(2*ratio**2)**3,2)
check("symmetric mean velocity ratio",1/(2*ratio**2),ratio)
check("heat advection through both sections",2*ratio**2*ratio*(u-f),u-f)

payload = dict(problem_id='computational-effects-arterial-bifurcation-t-s129380180438z', tool='SymPy', verified=True,
               source_sha256='f5c8231d73eec35938fe79ae67128b516ff10c083e348dfa06784cc5be93d68a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
