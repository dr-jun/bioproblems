# PMC3145618 · Methods, Hypergeometric tests, pgen.1002192.e013 and lineage reconstruction · https://pmc.ncbi.nlm.nih.gov/articles/PMC3145618/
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

B=s.binomial
def count(N,g,n,x):
    return sum(B(g,k)*B(N-g,n-k) for k in range(x,n+1))
check('published zero',B(2,3)*B(3,0)/B(5,2),0)
check('true tail',count(5,2,3,2)/B(5,3),R(3,10))
check('success count versus cumulative',count(4,2,2,1)/B(4,2),R(5,6))
for N,g,n in [(1,0,0),(1,1,1),(10,0,7),(10,10,7),(13,5,7),(14,7,14),(120,10,6)]:
    check('mass '+str((N,g,n)),count(N,g,n,0),B(N,n))
    check('falling first moment '+str((N,g,n)),sum(k*B(g,k)*B(N-g,n-k) for k in range(n+1)),R(n*g,N)*B(N,n))

payload = dict(problem_id='colon-stem-crypt-dynamics-nalpgen1002192', tool='SymPy', verified=True,
               source_sha256='a4b14b9df17686abcab31a53bf3b585fcb29c62c2b310ff3cae94839c9b77727', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
