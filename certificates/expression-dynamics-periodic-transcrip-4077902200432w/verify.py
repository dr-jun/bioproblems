# PMC9762028 · Methods, circular three- and five-sample peak rules and ranking thresholds · https://pmc.ncbi.nlm.nih.gov/articles/PMC9762028/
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

for v in [[13,6,15,11,8,1,2,3],[13,6,15,11,8,1,2,3,4,5]]:
    n=len(v)
    def roll(xs,h):return [sum(xs[(i+j)%n] for j in range(-h,h+1)) for i in range(n)]
    r=[sorted(v).index(x)+1 for x in v]
    S=roll(v,1)
    T=roll(r,1)
    check('two maximizers '+str(n),sum(2**i for i in range(n) if S[i]==max(S)),10)
    check('both meet rank threshold '+str(n),min(T[1],T[3]),3*n-5)
    check('different classifications '+str(n),sum(int(10*v[i]>3*S[i]) for i in [1,3]),1)
    check('five maximum '+str(n),max(roll(v,2)),53)
    check('five rank '+str(n),roll(r,2)[2],5*n-10)
    check('five k5 '+str(n),R(S[2],53),R(32,53))
check('strict boundary',R(3,10)-R(30,100),0)

payload = dict(problem_id='expression-dynamics-periodic-transcrip-4077902200432w', tool='SymPy', verified=True,
               source_sha256='0e23d60ec9273baf500e95b334497e1fa19df082a9cd3f7724014a924c998dd1', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
