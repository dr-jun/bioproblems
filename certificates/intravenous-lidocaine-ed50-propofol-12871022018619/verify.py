# PMC9575225 · Statistical analysis, Figs. 2–4 (independent crossover pairs), Results · https://pmc.ncbi.nlm.nih.gov/articles/PMC9575225/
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

groups=[
('L',[15,16,15,16,15,16,17,16,15,14,15,16,17,18,17,16,17,18,19,18,17,16,17,18,17,16,15,16,17,16],R(47,28),R(13,1050)),
('C',[15,16,17,18,17,16,17,18,17,18,17,16,17,18,19,20,19,18,19,20,21,20,19,18,19,20,19,20,19],R(263,140),R(11,700))]
for name,seq,avg,var in groups:
    # Ascending edges correspond to open markers. The final marker is open in both figures.
    movement=[x<y for x,y in zip(seq,seq[1:])]+[True]
    assert all(abs(x-y)==1 for x,y in zip(seq,seq[1:]))
    points=[R(x+y,20) for i,(x,y) in enumerate(zip(seq,seq[1:])) if movement[i] and not movement[i+1]]
    check(name+' count',len(points),7)
    check(name+' center',sum(points)/7,avg)
    check(name+' variance',sum((x-avg)**2 for x in points)/6,var)
check('difference',groups[1][2]-groups[0][2],R(1,5))
check('relative',1-groups[0][2]/groups[1][2],R(28,263))
check('narrative discrepancy',R(24,100)-R(1,5),R(1,25))

payload = dict(problem_id='intravenous-lidocaine-ed50-propofol-12871022018619', tool='SymPy', verified=True,
               source_sha256='75edff281214c467e22ed82ddb9c883b7c166b0a44ad380416a127be49d05853', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
