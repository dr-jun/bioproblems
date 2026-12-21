# PMC4378012 · Eqs. 1–4, Figs. 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4378012/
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

x,v,d,p,r,u,k,f,h,z=s.symbols('x v d p r u k f h z')
J=s.Matrix([[0,2*v*x*r],[2*v*p,2*v*x*u-d]])
check('local determinant',J.det(),-4*v**2*x*p*r)
check('two fate trace',J.trace().subs(u,-r),-2*v*x*r-d)
check('three fate trace',J.trace().subs(u,k*r),2*v*x*k*r-d)
check('set point branch',z/(z+p+(z-p)),R(1,2))
check('Lyapunov derivative',(x-z)*f-f*(x-h),f*(h-z))

payload = dict(problem_id='lineage-branching-strategy-proliferati-s1291501501228', tool='SymPy', verified=True,
               source_sha256='4c20f202b1d07911795e70ff8eca58f748835cfdb35d28e6c6ab8dbd9ff996db', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
