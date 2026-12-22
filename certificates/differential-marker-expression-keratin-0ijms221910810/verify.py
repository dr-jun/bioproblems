"""Reproducible checks for PMC8509450 · Results §§2.1–2.3, Methods, CFE, PD and aborted colonies equations."""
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


x,y,z=s.symbols('x y z',positive=True)
zero('additivity',s.expand_log(s.log(x/y)+s.log(y/z)-s.log(x/z),force=True))
check('PD scale',Q('3.3219')<s.log(10)/s.log(2)<Q('3.322'))
check('reported distribution',22+73+5==100)
check('endpoint order',20<52<67)
check('per-day rates',Q(20,25)<Q(52,48)<Q(67,60))
check('overlapping boundary',Q(1,20)==Q(5,100))
check('other boundary',Q(19,20)==Q(95,100))
check('partition example',[sum(20*a<=100 for a in range(101)),sum(100<20*a<=1900 for a in range(101)),sum(20*a>1900 for a in range(101))]==[6,90,5])
# Same signature average, either separation or overlap.
for pos,name in [([2]*6,'separated'),([1,1,1,3,3,3],'overlap')]:
    check(name+' mean',sum(pos)==12)
    check(name+' separation',(min(pos)>1)==(name=='separated'))


payload = dict(problem_id='differential-marker-expression-keratin-0ijms221910810', source_xml_sha256='2da884c86c77c5f562dc17aec56e42488fb4cb27bff19863d8c16dfa0a14a749',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
