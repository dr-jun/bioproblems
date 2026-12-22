"""Reproducible checks for PMC5885420 · Eqs. (1)–(2), Tables 1, 3 and 4, Discussion."""
import hashlib
import json
from pathlib import Path
import sympy as s
Q = s.Rational
checks = {}


def check(name, predicate, value=True):
    if not bool(predicate) or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expression):
    check(name, s.simplify(expression) == 0, 0)


# Percentages in tenths, spare volume in mL. Complete blocks without approvals have no lung metrics.
rows=[(15,480,394,160,1747,20),None,(15,387,270,129,2049,26),None,
(15,365,254,126,2124,29),None,(15,344,239,130,2197,29),None,(11,335,231,123,2223,26),
None,(3,365,255,141,2052,16),None,(1,297,203,124,2434,19),None,(6,291,197,120,2396,24),
(6,220,170,114,2391,26),(14,292,206,121,2308,32),(13,264,206,133,2454,31),(15,313,224,132,2299,31)]
def score(row):
    if row is None:
        return 0
    n,a,b,c,d,_=row
    return n+sum(int(v<=t) for v,ts in [(a,[550,440,385,330,275]),(b,[370,296,259,222,185]),(c,[250,200,175,150,125]),(-d,[-1500,-1800,-1950,-2100,-2250])] for t in ts)
scores=list(map(score,rows))
for i,row in enumerate(rows):
    check(f"plan {i}",scores[i]==(row[-1] if row else 0),scores[i])
check("finalists",[i for i,v in enumerate(scores) if v>30]==[16,17,18])
check("all 15 approved",[i for i,v in enumerate(scores) if v>30 and rows[i][0]==15]==[18])
check("time increment",Q(56-49,10)<1 and Q(60-49,10)>1 and Q(62-49,10)>1)
for name,ref,val in [('V5',480,313),('V10',394,224),('V20',160,132),('MLD',96,71)]:
    check(name,val<ref,Q(ref-val,10))
check("spinal mean",479<494<520)


payload = dict(problem_id='efficacy-virtual-block-objects-reducing-s1301401810123', source_xml_sha256='4acbe00252f43ea26615745ccb6dbd4241e6b287005192afd655b074689135e0',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
