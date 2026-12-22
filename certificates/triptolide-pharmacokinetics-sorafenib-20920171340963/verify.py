# PMC7011964 · Table 1, Papp, metabolic stability and intrinsic clearance · https://pmc.ncbi.nlm.nih.gov/articles/PMC7011964/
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

for label, pairs, sign in [('peak',[(4915,7238),(10931,17865),(23086,33281)],1),('AUC',[(76891,133512),(168973,293103),(336168,614131)],1),('oral clearance',[(2587,1409),(2921,1622),(2908,1532)],-1)]:
    check(label+' separated after rounding in three strata',sum(1 for x,y in pairs if sign*(y-x)>1),3)
check("intrinsic clearance change",R(324-517,10),-R(193,10))
check("control efflux ratio", 1 if R(521,200)<R(1820,697)<R(523,200) else 0,1)
check("printed treated efflux",1 if R(239,1000)<R(171,713)<R(24,100) else 0,1)
check("upper ratio after rounding", 1 if R(343,1425)<R(241,1000) else 0,1)
check("reverse flux needed if ratio and forward value exact",R(239,100)*R(713,100),R(170407,10000))
check("feasible reverse value 17.06 and reported ratio", int(1) if R(477,200)<R(1706,713)<R(479,200) else 0,1)
v,t,k=s.symbols('v t k',positive=True)
check("half life inverse",v*R(693,1000)/(R(693,1000)/k),v*k)
check("model volume 2000 control",R(1386,1)/R(268,10),R(3465,67))
check("model volume 2000 treated",R(1386,1)/R(428,10),R(3465,107))

payload = dict(problem_id='triptolide-pharmacokinetics-sorafenib-20920171340963', tool='SymPy', verified=True,
               source_sha256='d85a4f805c4ca037d71db23f8cf497613cf0bd461320237a132d0fc8d471f452', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
