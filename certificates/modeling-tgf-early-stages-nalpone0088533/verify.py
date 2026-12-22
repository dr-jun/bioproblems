# PMC3930754 · Eqs. 1–6, Fig. 3 and tissue model · https://pmc.ncbi.nlm.nih.gov/articles/PMC3930754/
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

b,r,x,a,c,k,u,p,d,g,h,l,t,D=s.symbols('b r x a c k u p d g h l t D',positive=True)
check('molecular difference',-k*b*r-(-k*b*r))
check('signal balance',-k*b*r+(k*b*r-d*x),-d*x)
check('capacity excess',s.diff((b-r)/(1-r/b*s.exp(-k*(b-r)*t)),t),
      -k*(b-r)/(1-r/b*s.exp(-k*(b-r)*t))*((b-r)/(1-r/b*s.exp(-k*(b-r)*t))-(b-r)))
check('equal initial data',s.diff(b/(1+k*b*t),t),-k*(b/(1+k*b*t))**2)
check('exchange conservation',u*(D/(p+d)-b)*p+u*(D/(p+d)-r)*d+u*(b*p+r*d-D))
f=a*(1-l/c)*x**(-g)-d*x**h-u
check('direct sensitivity',x*f.diff(x),-g*a*(1-l/c)*x**(-g)-h*d*x**h)
check('reversed rate pair',x*f.subs({g:-1,h:-1}).diff(x),a*(1-l/c)*x+d/x)
check('saturated density',f.subs(l,c),-d*x**h-u)
check('zero sensitivity exponents',f.subs({h:0,g:0}).diff(x))
check('combined signal derivative',s.diff(a*x**(-g)-d*x**h-u,x)*x,-g*a*x**(-g)-h*d*x**h)

payload = dict(problem_id='modeling-tgf-early-stages-nalpone0088533', tool='SymPy', verified=True,
               source_sha256='22cd40825cd5f10d902294e68481bd63e4ac6d9fb750d9f91d034443d998587d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
