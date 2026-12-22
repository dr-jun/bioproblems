# PMC11970947 · Eqs. (2)–(7), Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11970947/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,b=s.symbols('a b',positive=True)
check('Re one empirical coefficient',24*(1+R(15,100)),R(138,5))
check('Re one discrepancy',R(138,5)-R(44,100),R(679,25))
check('drag product at rest',s.limit(24*(1+R(15,100)*a**R(687,1000)),a,0),24)
check('contrast gap',b/a-(b/(1+b))/(a/(1+a)),b*(b-a)/(a*(1+b)))
for i,(A,B,C,l,h,t) in enumerate([(21,87,141,12938,11831,109),(24,167,219,17658,13737,129),(42,410,465,20739,14939,139)]):
 for base,Z,j in [(3,B,l),(5,C,h)]:
  assert base**j*A**10000<Z**10000<base**(j+1)*A**10000
  check('log enclosure '+str((i,base)),R(j+1,10000)-R(j,10000),R(1,10000))
 assert R(2*t-1,200)<R(l,h+1)<R(l+1,h)<R(2*t+1,200)
 check('ratio rounded '+str(i),R(t,100)*100,t)

payload = dict(problem_id='development-multiphase-perfusion-model-s427570220150x', tool='SymPy', verified=True,
               source_sha256='d0e36675649209fcaae383a5ed4ff61239435a519063edb4579ef9128a7c2b63', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
