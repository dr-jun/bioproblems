# PMC10521976 · Barcode growth rates, frequency filter and biological replicates · https://pmc.ncbi.nlm.nih.gov/articles/PMC10521976/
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

a,b,A,B,q=s.symbols('a b A B q',positive=True)
F=(b/B)/(a/A)
check('scale invariance',F.subs({B:q*B,b:q*b}),F)
check('absolute adjustment',s.expand_log(s.log(F)+s.log(B/A)-s.log(b/a)))
check('shrinking clone',F.subs({a:10,A:100,b:6,B:30}),2)
check('growing clone',F.subs({a:10,A:100,b:24,B:120}),2)
check('majority detection',sum(s.binomial(3,i)*q**i*(1-q)**(3-i) for i in (2,3)),q**2*(3-2*q))

payload = dict(problem_id='investigation-evolutionary-dynamics-dr-nalpone0291942', tool='SymPy', verified=True,
               source_sha256='ed65334f8c08659e00965729c6971420a4d5a70947220fa083e35d4e4e804194', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
