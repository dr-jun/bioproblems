# arXiv:1611.06851v1 · IRT ratios, eta decomposition, reversibility and Table 1 · https://arxiv.org/abs/1611.06851v1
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

a,b,c,z,t=s.symbols('a b c z t',positive=True)
check('cumulative reflected',1-(a+b)/(a+b+c),c/(a+b+c))
check('adjacent reflected',1-a/(a+b),b/(b+a))
check('logit complement',1-1/(1+z),1/(1+1/z))
p0,p1,p2=1/(1+z),z/(1+z)**2,z**2/(1+z)**2
check('sequential sum',p0+p1+p2,1)
check('equal conditional intercepts',p1/(p1+p2),p0)
g=p2/(1-p2)
check('reversed odds',g,z**2/(1+2*z))
check('odds per latent scale one',(g/z).subs(z,1),R(1,3))
check('odds per latent scale two',(g/z).subs(z,2),R(2,5))
check('nonlinear change in log odds',s.diff(g/z,z),1/(1+2*z)**2)
check('location equivalence',(a+t)-(b+t),a-b)

payload = dict(problem_id='item-response-longitudinal-health-related-161106851', tool='SymPy', verified=True,
               source_sha256='1cd79d7162506c8789392c7d98ee34587a2e64b37e6bc09a87e4a4a9431dd672', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
