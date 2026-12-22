# PMC12349063 · §3.4, Eq. (1), Table 6, Fig. 11, response surfaces · https://pmc.ncbi.nlm.nih.gov/articles/PMC12349063/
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

rows=[(1039, 151, 485), (452, 662, 388), (886, 406, 418), (999, 116, 509), (894, 48, 580), (925, 177, 486), (1013, 75, 479), (931, 84, 492), (1084, 105, 466), (1452, 98, 504), (1426, 99, 509), (686, 30, 592), (1220, 105, 447), (766, 37, 583), (1072, 76, 542)]
times=[5,15,30,60,120,240]
first=[60, 5, 15, 120, 240, 60, 240, 240, 240, 240, 240, 240, None, 240, 240]
for j,(a,b,m) in enumerate(rows):
    for t in times:
        val=s.sign(s.Integer(b)**1000*t**m-s.Integer(a)**1000)
        check('Table 6 R%d at %d min'%(j+1,t),val,1 if first[j] and t>=first[j] else -1)
x=s.symbols('x',positive=True)
check('inverse square root back-transform sensitivity',s.diff(x**-2,x),-2/x**3)

payload = dict(problem_id='three-dimensional-printing-personalize-0polym17152126', tool='SymPy', verified=True,
               source_sha256='00b49c8f375b92b0fb5b34c1dea2ca84ffcebc721326fcee956ad8ccb708a7a0', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
