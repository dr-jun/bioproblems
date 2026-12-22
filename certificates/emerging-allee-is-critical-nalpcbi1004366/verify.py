# PMC4559422 · Eqs. (1)–(6), Fig. 2 and Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4559422/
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

x,k,t,r,d=s.symbols('x k t r d',real=True)
z=1/(1+s.exp(2*k*(t-x)))
H=z*(1-x)
G=2*k*(1-x)*(1-z)-1
check('growth derivative',H.diff(x),z*G)
check('slope test strictly decreases for positive switch',G.diff(x),-2*k*(1-z)*(1+2*k*(1-x)*z))
F=x*(r*H-d)
check('extinction eigenvalue',F.diff(x).subs(x,0),r*z.subs(x,0)-d)
check('capacity flow',F.subs(x,1),-d)
u=1-x
E=2*100*(R(999,1000)-x)
check('exp tangent lower barrier',1+1+E-100*u,100*u+R(9,5))
check('excess death at low density',E.subs(x,R(1,4)),R(749,5))
check('flat switch equilibrium',F.subs(k,0).subs(x,1-2*d/r))

payload = dict(problem_id='emerging-allee-is-critical-nalpcbi1004366', tool='SymPy', verified=True,
               source_sha256='aba7801bb67a9e0f4b7dc51c2aa9e4242c6458be291baa9eb4611cb88abd23f1', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
