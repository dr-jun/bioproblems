# PMC8590129 · Eq. 1 and Figs. 1–10, discussion and conclusion · https://pmc.ncbi.nlm.nih.gov/articles/PMC8590129/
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

r,x,a=s.symbols('r x a',real=True)
f=lambda y:y+r*s.sin(y)
check('translate',s.trigsimp(f(x+2*s.pi)-f(x)),2*s.pi)
check('reflect',f(-x),-f(x))
check('local flip',f(x).diff(x).subs(x,s.pi),1-r)
check('symmetric cycle',f(s.pi-a)-s.pi-a,r*s.sin(a)-2*a)
check('symmetric multiplier',f(x).diff(x).subs(x,s.pi-a)*f(x).diff(x).subs(x,s.pi+a),(1-r*s.cos(a))**2)
check('emerging cycle',s.limit((2*a/s.sin(a)-2)/a**2,a,0),R(1,3))
check('multiplier at pi', (1-r*s.cos(a)).subs({a:s.pi/2,r:s.pi}),1)
check('invariant-cell tangency',s.diff(x+r*s.sin(x),x).subs(r,-1/s.cos(x)))
v=[s.Integer(-1),-1,2]
moment=lambda n:sum(t**n for t in v)/3
check('printed statistic',moment(3)/s.sqrt(moment(2)),s.sqrt(2))
check('reflect changes printed sign',-moment(3)/s.sqrt(moment(2)),-s.sqrt(2))
check('corrected fourth moment',moment(4)/moment(2)**2,R(3,2))

payload = dict(problem_id='various-bifurcations-development-stem-cells-11734021003227', tool='SymPy', verified=True,
               source_sha256='8a333613b1d41283964023bb91807a2d242b3d5d8a3f7d7161f05858ec81e39e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
