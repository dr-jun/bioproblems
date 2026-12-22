# PMC11968489 · Pharmacokinetic analysis (C24h/kel and ln2/kel), Table 1, Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11968489/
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

t,c,k,A,d=s.symbols('t c k A d',positive=True)
check('terminal integral',s.integrate(c*s.exp(-k*t),(t,0,s.oo)),c/k)
check('half life',c*s.exp(-k*s.log(2)/k),c/2)
check('omitted area',(A+c/k)-c/k,A)
check('clearance distortion',d/(c/k)-d/(A+c/k),A*d*k**2/(c*(A*k+c)))
check('volume',d/(A+c/k)/k,d/(A*k+c))
for i,(area,total,diff) in enumerate([(3813,12293,8480),(3463,7242,3779),(5179,13107,7928),(5320,11969,6649),(4293,9013,4720),(2826,5086,2260),(5443,12986,7543),(4857,10188,5331)]):
    check('Table 1 tail '+str(i),R(total-area,100),R(diff,100))

payload = dict(problem_id='impact-circadian-rhythm-disruption-00204025039687', tool='SymPy', verified=True,
               source_sha256='5495167d515eaf78af113a802324debf826bfd89770ada948d794a5ee155ad5f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
