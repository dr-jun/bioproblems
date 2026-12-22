# arXiv:1503.01915v1 · Reduced model nd5–nd7, Fig. 2, stochastic forcing · https://arxiv.org/abs/1503.01915v1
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

x,y,a,b,t,u=s.symbols('x y a b t u',positive=True)
H=lambda z:1/(1+b*z**5)
alpha=x*(1+b*x**5)
check('steady',alpha*H(x),x)
check('slope threshold',-alpha*H(x).diff(x)-1,(4*b*x**5-1)/(1+b*x**5))
critical=R(5,4)*(R(1,400))**R(1,5)
check('critical fifth power',critical**5,R(5,4)**5/400)
assert R('0.37713')<critical<R('0.37715')
L=t+t**2+t**3+t**4
check('unequal branch',t*(1+1/L)-(1+t**5/L))
alpha5=(1+t**5/L)**5/(b*L)
check('branch at one',alpha5.subs({t:1,b:100}),critical**5)
d=s.cancel(alpha5.diff(t)).as_numer_denom()[0]
c=s.Poly(s.cancel(d/(t-1)).subs(t,u+1),u)
assert all(v.is_positive for v in c.all_coeffs())
prod=25*t**5/((L+t**5)*(L+1))
check('loop gain',prod,25*t**4/(1+L)**2)
check('strict gain slack',1+L-5*t**2,(t-1)**2*(t**2+3*t+1))
check('negative input step',R('0.01')+R('0.1')*(-1),R('-.09'))

payload = dict(problem_id='extrinsic-noise-effect-lateral-inhibition-150301915', tool='SymPy', verified=True,
               source_sha256='65b05e3aa4d6a2e8d8bad9990ba52e1018e132eba699402e5575372276474402', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
