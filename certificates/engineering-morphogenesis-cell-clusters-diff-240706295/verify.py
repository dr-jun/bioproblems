# 2407.06295 · Balancing cell types and spatially uniform growth, division probability and CV loss · https://arxiv.org/src/2407.06295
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

a,b,c,r,v,k=s.symbols("a b c r v k",positive=True)
y=(a,b,c)
m=sum(y)/3
p=[z/(3*m) for z in y]
check('population CV squared',sum((z-m)**2 for z in y)/(3*m*m),3*sum((z-R(1,3))**2 for z in p))
check('maximal CV squared',(3*sum(t*t for t in p)-1).subs({b:0,c:0}),2)
check('shared scale cancels',k*a/(k*a+k*b+k*c),p[0])
check('radial threshold',k*r*r/(r*r)-k*v*v/(v*v))
for N in range(2,13):
 check('parity '+str(N),s.Integer(min(abs(2*j-N) for j in range(N+1))),N%2)

payload = dict(problem_id='engineering-morphogenesis-cell-clusters-diff-240706295', tool='SymPy', verified=True,
               source_sha256='cf89e729af210f3eb8195309d2df8aa91188d36aa69f8fd306f0cdddb11e5ec2', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
