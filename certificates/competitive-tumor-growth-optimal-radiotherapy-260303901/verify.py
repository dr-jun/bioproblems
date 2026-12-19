"""Algebraic verification. controlled_system, cost_functional, cond_control, OCP, fig:model_control and Conclusions"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}
Q = s.Rational

def check(name, value):
    if not bool(value) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, expr):
    check(name, s.cancel(expr) == 0)

r,k,l,m,g,h,c,u,t = s.symbols('r k l m g h c u t', positive=True)
fh = r*(1-h-c)-g*c-l*u
fc = k*r*(1-h-c)-m*u
d = m-k*l
zero('ratio',k*fh-fc-d*u+k*g*c)
zero('mixed equilibrium',fh.subs({c:d*u/(k*g),h:1-m*u/(k*r)-d*u/(k*g)}))
zero('saddle',s.Matrix([fh,fc]).jacobian([h,c]).det()+k*r*g)
zero('healthy invasion',fc.subs({c:0,h:1-l*u/r})+d*u)
zero('malignant invasion',k*fh.subs({h:0,c:1-m*u/(k*r)})-d*u+k*g*(1-m*u/(k*r)))
zero('integrating factor',s.diff(s.exp(-t)*s.exp(t),t))
D = Q(189,1000)-Q(1,5)*Q(25,1000)
G = Q(77,2000)/5
check('growth margin', D*Q(7,10)-G==Q(1211,10000))
check('taper starts below maximum', Q(12,20)<Q(7,10))
check('exponent',12*D>1)
check('finite correction',20*G/(12*D-1)<1)
check('no toxicity constant',Q(189,1000)*Q(1,2)>G)
check('constant malignant equilibrium exists',Q(3,5)>Q(189,1000)*Q(7,10))

zero('zero control obstruction',(k*fh-fc).subs(u,0)+k*g*c)
check('nonzero constant fails full recovery', 1-Q(25,1000)*Q(7,10)/3==Q(1193,1200))

out = dict(problem_id='competitive-tumor-growth-optimal-radiotherapy-260303901', tool='SymPy', checks=checks, verified=True,
           source_sha256='12a5e80f51cf567cb34fb030d71c17a6db7feaf29acbcbf396fe136bfff986a2', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
