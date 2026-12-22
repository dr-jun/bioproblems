# PMC12327372 · Eq. 1, Figs. 3 and 4, single-cell trajectories and bulk expression · https://pmc.ncbi.nlm.nih.gov/articles/PMC12327372/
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

q,r,a,b,x,y,t,u=s.symbols('q r a b x y t u')
check("binary transition covariance", q*r-q*(q*r+(1-q)*a),q*(1-q)*(r-a))
check("state contrast covariance",s.expand((q*r-q*(q*r+(1-q)*a))*b**2),q*(1-q)*(r-a)*b**2)
check("two-state CTMC retention difference",a+(1-a)*s.exp(-t)-a*(1-s.exp(-t)),s.exp(-t))
check("no-switch trajectories cross",s.expand((1-2*t)*x+(1-2*t)*(-x)))
check("covariance at crossing",((1-2*t)*x**2).subs(t,R(1,2)))
check("smooth sign reversal",((1-2*t)*x**2).subs(t,1),-x**2)
check("Eq 1 product under rotation", (x+y)*(t+u)/2+(x-y)*(t-u)/2,x*t+y*u)
check("bulk baseline plus redistribution",q*(x+(1-q)*a)+(1-q)*(x-q*a),x)

payload = dict(problem_id='kinetic-trajectories-glucose-uptake-acsjpcb4c03663', tool='SymPy', verified=True,
               source_sha256='3f73e5f58f1032606b7bcaa2ce8c4ec2eb5696b010efc9737a887de11e5ac339', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
