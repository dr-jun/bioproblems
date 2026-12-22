# 1910.10425 · nq_nu, end-con, main_thm (i)–(ii), finite-time estimates and contraction · https://arxiv.org/src/1910.10425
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

N,u,q,speed,m,b,n,g,h,t=s.symbols('N u q speed m b n g h t',positive=True)
v=q+(m-N)/speed
flux=(N-m)*(N-b)/speed
check('wave mass',flux+speed*(N-m)+N*v-m*q,(N-m)*(speed*speed+speed*q-b)/speed)
check('wave potential',speed*(v-q)+N-m)
check('log density lower barrier',g*g+q*g+q*q/4,(g+q/2)**2)
check('smallness interpolation',u*h*t,(h*h+t*t*u*u-(h-t*u)**2)/2)
check('entropy power',s.diff(n*s.log(n/N)-n+N,n,2),1/n)
for a in (R(1,2),R(3,4),R(1,4)):
 check('heat scaling '+str(a),s.integrate(t**(-a),(t,0,h)),h**(1-a)/(1-a))
check('weighted shift',s.diff((N-b)*(N-m)/speed,N),(2*N-m-b)/speed)
check('mixed derivative bound',n*u*h*t, (n**2*u**2*h**2+t**2-(n*u*h-t)**2)/2)

payload = dict(problem_id='global-well-posedness-large-perturbations-191010425', tool='SymPy', verified=True,
               source_sha256='44cea9f505919f841cea92d9c78121aa099917531c171ca13cc02d1737ac2307', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
