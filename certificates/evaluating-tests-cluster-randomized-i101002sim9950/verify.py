# arXiv:2209.04364 · Methods, Problem setup, Methods compared, Simulation scenarios, PROUD trial · https://arxiv.org/abs/2209.04364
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

from math import comb
for N,goal in [(comb(10,5),12),(comb(20,10),9237),(2**6,3)]:
    check(f'nonrandomized tail cap {N}',s.floor(R(N,20)),goal)
    check(f'boundary randomization {N}',(goal+R(N%20,20))/N,R(1,20))
# A six-pair illustration. Within each pair one clinic receives each arm.
from itertools import product
scores=[abs(sum(a*b for a,b in zip(w,(1,1,2,2,3,3)))) for w in product((-1,1),repeat=6)]
def mass(v):
    return R(sum(w>=v for w in scores),64)
check('tied largest score',mass(12),R(1,32))
check('at nominal 5%',R(sum(1 for v in scores if mass(v)<=R(1,20)),64),R(1,32))
check('null score sign illustration',R(33*934,967*66),R(467,967))

payload = dict(problem_id='evaluating-tests-cluster-randomized-i101002sim9950', tool='SymPy', verified=True,
               source_sha256='b8bf848900586cc5b49e3c022327750bc0d41f93e9a3f2d5f1476ad9aeb02cfe', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
