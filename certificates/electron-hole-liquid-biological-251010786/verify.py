# 2510.10786 · Eqs liquid, flash, kinetics, z, dndt, u, kinetics1 and kinsol · https://arxiv.org/src/2510.10786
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

z,n,A,h,t,u,g=s.symbols('z n A h t u g',positive=True)
w=A*z*n**R(1,3)
nd=g-n*s.exp(-w)/t
for power in (1,2):
 q=z**(power-1)*w
 check('chain factor '+str(power),s.diff(q,z)*z/h+s.diff(q,n)*nd,q*(power/h+g/(3*n)-s.exp(-w)/(3*t)))
check('no-source corrected integrand',3*t*s.exp(u)/(u*(3*t*s.exp(u)-h))*u*(1/h-s.exp(-u)/(3*t)),1/h)
check('printed plus law integrated',t*s.exp(u)/(u*(3*t*s.exp(u)+h))*u*(1/h+s.exp(-u)/(3*t)),1/(3*h))
check('peak loss',s.diff(u**3*s.exp(-u),u),u*u*(3-u)*s.exp(-u))
check('yield balance',nd+n*s.exp(-w)/t,g)
check('sign at unit test',3*(1-R(1,6)-1),-R(1,2))

payload = dict(problem_id='electron-hole-liquid-biological-251010786', tool='SymPy', verified=True,
               source_sha256='f0d5ac7bcb5a866aebd0df626c2bf8fe7399f68c91f129e2acb26094e907c5e9', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
