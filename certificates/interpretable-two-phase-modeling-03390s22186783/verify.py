# PMC9503480 · Sections 2–3, phase I and II, Eqs. (1)–(8) · https://pmc.ncbi.nlm.nih.gov/articles/PMC9503480/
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

q=[s.Integer(1)]+list(s.symbols('q1:7'))
h=[q[j]-q[j+1] for j in range(6)]
a=s.Symbol('a')
D=1-q[6]
L=sum(6*j*h[j] for j in range(6))
check('telescoping',sum(h),D)
check('lower bound tail sum',L,6*sum(q[1:6])-30*q[6])
for j in range(7):
    check('recover survival at month '+str(6*j),q[6]+sum(h[j:]),q[j])
for width in (5,6):
    check('moment interpolation '+str(width),sum(h[j]*((1-a)*6*j+a*(6*j+width)) for j in range(6)),L+width*a*D)
for m in range(37):
    labels=[int(m>=6*j) for j in range(7)]
    assert sum(labels)==m//6+1
    if m<36:
        low=sum(6*j*(labels[j]-labels[j+1]) for j in range(6))
        assert low<=m<=low+5
check('month 36 belongs to surviving class',int(36>=36),1)
b,z=s.symbols('b z')
check('relative odds',(s.exp(b+z)-s.exp(z))/s.exp(z),s.exp(b)-1)
check('two true deaths, one correctly predicted, absolute errors 0 and 12',R(0+12,2),6)

payload = dict(problem_id='interpretable-two-phase-modeling-03390s22186783', tool='SymPy', verified=True,
               source_sha256='c98393a43051976e79b2b01b39c556dbe3e950e74c7bf6efdad00eabd2fa0d6d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
