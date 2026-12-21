# PMC6097610 · Long-term equipotency due to MaSC mixing, Figs. 1, 4–5 and Extended Data Figs. 2c, 6, 8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6097610/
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

q,z,n,j=s.symbols('q z N j')
F=q+(1-q)*z**2
check('offspring fixed point',F-z,(z-1)*((1-q)*z-q))
check('mean buds',F.diff(z).subs(z,1),2*(1-q))
check('critical variance',(F.diff(z,2)+F.diff(z)-F.diff(z)**2).subs({q:R(1,2),z:1}),1)
# Example of exchangeability: duplicate and split at random without replacement.
for N in [1,2,7,12]:
    for J in range(N+1):
        law=[s.binomial(2*J,k)*s.binomial(2*N-2*J,N-k)/s.binomial(2*N,N) for k in range(N+1)]
        check('mass '+str((N,J)),sum(law),1)
        check('neutral label '+str((N,J)),sum(k*p for k,p in enumerate(law)),J)
        check('heterozygosity '+str((N,J)),sum(k*(N-k)*p for k,p in enumerate(law)),R(2*(N-1)*J*(N-J),2*N-1))

payload = dict(problem_id='identity-dynamics-mammary-stem-cells-038nature21046', tool='SymPy', verified=True,
               source_sha256='45f58d39c0b531809df99719b09ed25afef1df3e553bf53d3775206cce73a95c', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
