# PMC13120744 · Eqs. (9)–(16), Exposure–safety analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC13120744/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

w,d,t,k,r,F,D=s.symbols('w d t k r F D',positive=True)
CL=R(125,10000)*w**R(3,4)*d**R(97,50)
V=R(238,1000)*w
check('weight elasticity',s.diff(CL,w)*w/CL,R(3,4))
check('age elasticity',s.diff(CL,d)*d/CL,R(97,50))
check('elimination',CL/V,R(25,476)*d**R(97,50)*w**(-R(1,4)))
check('exposure contrast',(F*D/CL).subs(w,16*w)/(F*D/CL),R(1,8))
C=F*D*k*(s.exp(-r*t)-s.exp(-k*t))/(V*(k-r))
check('initial',C.subs(t,0))
check('elimination',s.diff(C,t)+r*C,F*D*k*s.exp(-k*t)/V)
check('equal rates',s.limit(C,r,k),F*D*k*t*s.exp(-k*t)/V)
check('equal rate area',s.integrate(F*D*k*t*s.exp(-k*t)/V,(t,0,s.oo)),F*D/(k*V))
for beta in ['-0.000160','0.00000260','0.000395']:
 check('log-odds change '+beta,1000*R(beta),R({'-0.000160':'-0.16','0.00000260':'0.0026','0.000395':'0.395'}[beta]))

payload = dict(problem_id='population-pharmacokinetics-exposure-s-01002jcph70186', tool='SymPy', verified=True,
               source_sha256='88cdad69bfab36b5aea13a01cedcff57b5253eec9baf47b361c2eca94dc71c34', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
