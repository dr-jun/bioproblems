# PMC6286806 · Eqs. (1)–(4), Table 1, Modelling results · https://pmc.ncbi.nlm.nih.gov/articles/PMC6286806/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,b,K,g,t,S,B,C,D,r,l,u,v,m=s.symbols('a b K g t S B C D r l u v m',positive=True)
F=lambda x:a*B+b*S*(1-x/K)-g*x
h=g+b*S/K
check('capacity crossing',F(K),a*B-g*K)
check('frozen equilibrium',F((a*B+b*S)/h))
check('loss contraction',F(u)-F(v),-h*(u-v))
pulse=S+C*s.exp(-r*t)*(1-s.exp(-l*t))
q=g*t+b/K*(S*t+C*((1-s.exp(-r*t))/r-(1-s.exp(-(r+l)*t))/(r+l)))
check('signal primitive',s.diff(q,t),g+b*pulse/K)
check('zero pulse rates limit',s.limit((1-s.exp(-r*t))/r,r,0),t)
x=s.Function('M')(t)
blood=C*s.exp(-u*t)+D*s.exp(-v*t)
check('integrating factor',s.diff(x*s.exp(q),t).subs(s.diff(x,t),F(x).subs({S:pulse,B:blood})),s.exp(q)*(a*blood+b*pulse))
check('confluent input',s.diff(t*s.exp(-g*t),t)+g*t*s.exp(-g*t),s.exp(-g*t))
check('constant signal confounding',F(m).subs({g:g+b*S/(2*K),K:2*K},simultaneous=True),F(m))
check('table 1 normal liver initial boundary',R(64,100)*(2940000000+112000)-R(4,100)*4630000,1881486480)

payload = dict(problem_id='modelling-sdf-cxcr4-regulated-07717peerj6072', tool='SymPy', verified=True,
               source_sha256='634cea852b9620a093ebfd04ac943e0f83b97189433e1a8c70c2da76724fac91', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
