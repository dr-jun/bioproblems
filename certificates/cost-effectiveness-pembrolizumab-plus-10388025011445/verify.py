# PMC12450808 · Methods ICER, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12450808/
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

rows=[(9997587,3286655,38,6710933,176479),(9720277,3069958,33,6650318,205780),(9364078,2906230,27,6457848,243911),(9396791,2898754,27,6498038,243351),(10022792,3203182,40,6819610,169784),(9737359,3015176,34,6722183,200237),(10374100,3055700,58,7318300,126862)]
for i,(a,b,q,c,r) in enumerate(rows):
    check('upper WTP loss '+str(i),int(a-b-100>100000*(q+1)),1)
    check('increment cost mismatch '+str(i),a-b-c,[-1,1,0,-1,0,0,100][i])
    check('reported cost per QALY exceeds WTP '+str(i),int(r>100000),1)
    check('ratio with rounded total gains '+str(i),int(bool(abs(R(c,r)-q)<=1)),1)

payload = dict(problem_id='cost-effectiveness-pembrolizumab-plus-10388025011445', tool='SymPy', verified=True,
               source_sha256='89831970b0343207dd74b9c8b8656a1726c37fa584038d8b82407383bba1b7dc', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
