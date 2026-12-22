# arXiv:1706.01113v1 · Model, phase diagram, Mean square displacement in the solid phases · https://arxiv.org/abs/1706.01113v1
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

a,d,v,t,j,w=s.symbols('a d v t j w',positive=True)
M=2*v**2/(a-d)*((1-s.exp(-(a+d)*t))/(a+d)-(1-s.exp(-2*a*t))/(2*a))
C=v*(1-s.exp(-(a+d)*t))/(a+d)
check('projection',C.diff(t)+(a+d)*C,v)
check('centered start',M.subs(t,0))
check('moment dynamics',M.diff(t)+2*a*M,2*v*C)
check('infinite time',2*v**2/(a-d)*(1/(a+d)-1/(2*a)),v**2/a/(a+d))
check('resonant limit',s.limit(M,d,a),v**2/(2*a**2)*(1-(1+2*a*t)*s.exp(-2*a*t)))
check('printed limit discrepancy a=1 d=3',R(1,2)*(1-R(1,3))/(1-R(1,9))-R(1,4),R(1,8))
b=a+j*(1-v/w)
F=s.Matrix([[0,1],[-j*a,-b]])
S=s.diag(v**2*d/(j*a*b),v**2*d/b)
assert (F*S+S*F.T+s.diag(0,2*d*v**2)).applyfunc(s.factor)==s.zeros(2)
check('determinant',F.det(),j*a)
check('threshold',w*b,(a+j)*w-j*v)
check('printed vs exact damping example',b.subs({a:1,j:1,v:2,w:1}),0)
check('OU rate',s.diff(1-s.exp(-2*a*t),t).subs(t,0),2*a)

payload = dict(problem_id='flocking-transition-confluent-tissues-170601113', tool='SymPy', verified=True,
               source_sha256='059b2167971bd7636c1434cd7648e4e8da206413fab15c5147edcc473952d36f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
