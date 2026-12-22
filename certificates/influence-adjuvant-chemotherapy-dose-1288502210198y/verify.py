# PMC9628061 · Methods, Study procedures, Overall survival with dose intensity, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9628061/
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

for label,per,count,total in [('capecitabine',1000*2*14,8,224000),('CAPOX oxaliplatin',130,8,1040),('FOLFOX oxaliplatin',85,12,1020),('5-FU',400+2400,12,33600)]:
    check('total '+label,per*count,total)
    check('80 percent '+label,R(per*count*4,5),R(total*4,5))
    check('first complete cycle count above 80% '+label,s.floor(R(4*count,5))+1,7 if count==8 else 10)
a,b=s.symbols('a b')
check('combined 5-FU', (400*a+2400*b)/2800,(a+6*b)/7)
check('bolus omission',(2400*12)/s.Integer(33600),R(6,7))

payload = dict(problem_id='influence-adjuvant-chemotherapy-dose-1288502210198y', tool='SymPy', verified=True,
               source_sha256='b79a3a483dd2b863f9ba9acf9c9d01b5b2988c4ad1173c3cb71c66f2ff62524a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
