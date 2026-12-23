# PMC9240120 · Sensitivity analysis, Tables 6–8, Figs. 3–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9240120/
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

rows=[(1638806,1825033,8732,8513,219),(1844213,2055413,9602,9349,253),(1618043,1827426,8554,8503,52),(821748,741448,8726,8497,228),(1286199,1372707,8765,8554,211),(761595,685633,8599,8566,33)]
for j,(a,b,x,y,q) in enumerate(rows):
    check('effect rounding '+str(j),int(abs(x-y-q)<=1),1)
    check('robust net benefit '+str(j),int(5000*(x-y-1)>a-b+1),1)
    check('cost direction '+str(j),int(a<b),int(j not in (3,5)))
for j,(a,b) in enumerate([(552,962),(897,1098),(305,389),(759,1065),(16,32)]):
    check('event order '+str(j),int(a+1<b),1)
check('fourth scenario, printed cost gap',761595-685633,75962)
check('annual threshold order',int(bool(R(80301,228)<R(75961,34))),1)

payload = dict(problem_id='cost-effectiveness-initiating-type-13300022012708', tool='SymPy', verified=True,
               source_sha256='5a0490dddf972d381decfcf15065afdf8fc490f8bfc5d68858ce494b120db583', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
