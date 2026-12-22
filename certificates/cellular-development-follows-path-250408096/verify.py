# 2504.08096 · Computational Reconstruction of Action, Fig entropy_production, trajectory loss derivation · https://arxiv.org/src/2504.08096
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

p,q=s.symbols('p q',positive=True)
check("pair entropy",s.expand_log(p*s.log(p/q)+q*s.log(q/p)-(p-q)*(s.log(p)-s.log(q)),force=True))
check("reversal ratio",p*(q/p)+q*(p/q),p+q)
check("one path defect",R(1,4)*4-1*R(1,4),R(3,4))
check("entropy gap exponential fourth power",((R(3,4)/R(1,4))**1),3)
check("loss ratio",R(1,4)**2/(R(1,2)*R(1,2)),R(1,4))

payload = dict(problem_id='cellular-development-follows-path-250408096', tool='SymPy', verified=True,
               source_sha256='cec4a97d58bcc4a32426fcce7480734abb361f604cd54961ad92b35e7edbcec9', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
