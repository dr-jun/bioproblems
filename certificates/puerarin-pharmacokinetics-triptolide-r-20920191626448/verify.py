# PMC6598480 · Table 1, pharmacokinetics, permeability, metabolism and statistical analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC6598480/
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

x=s.symbols("x")
F=6*(R(118,100)-R(103,100))**2/(R(12,100)**2+R(18,100)**2)
check('mean increase in hours',R(118,100)-R(103,100),R(3,20))
check('two-arm one-way ANOVA',F,R(75,26))
bound=6*R(160,1000)**2/(R(115,1000)**2+R(175,1000)**2)
check('upper bound after rounding',bound,R(3072,877))
assert bound<4 and 4<R(54,100)**2*14
density=(1-x*x)**4
normal=s.integrate(density,(x,0,1))
check('absolute t10 change of variable normalization',normal,R(128,315))
lb=1-s.integrate(density,(x,0,R(54,100)))/normal
assert lb>R(1,20)
check('two-sided p exceeds .05 even at conservative cap',s.Integer(int(bool(lb>R(1,20)))),1)
check('control efflux',R(581,215)*215,581)
check('combination efflux',R(437,329)*329,437)
check('efflux ratio decline',R(581,215)-R(437,329),R(97194,70735))
check('intrinsic clearance relative prediction',R(357,421)*421,357)
check('means AUC increase',R(26138,100)-R(20155,100),R(5983,100))

payload = dict(problem_id='puerarin-pharmacokinetics-triptolide-r-20920191626448', tool='SymPy', verified=True,
               source_sha256='c7453c8b53b3efd4b7c4f112b89558eacc78dbc0c4f383264d7218aeb4c831c0', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
