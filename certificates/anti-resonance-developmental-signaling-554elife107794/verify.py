# PMC12823063 · Fig. 4, Fig. 5, Appendix 3 (21)–(41), main (3)–(10) · https://pmc.ncbi.nlm.nih.gov/articles/PMC12823063/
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

p,q,d,r,x,y,h,t=s.symbols('p q d r x y h t',positive=True)
B=1+r
hi=1+r*d*p/(d*p+(1-d)*q)
mid=B/(B-r*d)
check('Eq39 gap',hi-mid,r*d*(1-d)*(B*p-q)/((d*p+(1-d)*q)*(B-r*d)))
H=lambda z:z**2/(z**2+h**2)
check('Hill bottleneck',d*H(r)-H(mid-1),d*(1-d)*r**2*(h**2*(1+2*r+r**2*(1-d))-r**2*d)/((r**2+h**2)*(r**2*d**2+h**2*(B-r*d)**2)))
g=r*x*(1-x)/(1+r*x)
check('logit concavity',s.diff(g,x,2),-2*r*B/(1+r*x)**3)
a0=y*(1-x)/(1-x*y)
a1=1-(1-a0)*x
check('cycle',a1*y,a0)
check('slope of return',x*y,1-(1-x*y))
u=s.symbols('u',positive=True)
on=1-(1-u)*s.exp(-p*t)
off=u*s.exp(-q*t)
for name,b,integ in [('on',on,(t+s.log((1+r*on)/(1+r*u))/p)/B),
                     ('off',off,t-s.log((1+r*u)/(1+r*off))/q)]:
    check('primitive '+name,s.diff(integ,t),1/(1+r*b))
    check('origin '+name,integ.subs(t,0))
check('Eq23 minus sign at unit offset and h=2',s.Rational(1,-3)-R(1,5),-R(8,15))
check('Eq37 wrong denominator at t=0, u=1/2, r=2 and kb=1',R(2,1)/(1+R(1,2)),R(4,3))
check('pulse witness hi',hi.subs({p:1,q:1,d:R(1,2),r:1}),R(3,2))
check('pulse witness mid',mid.subs({d:R(1,2),r:1}),R(4,3))
check('Hill outputs at high and low',H(R(1,2)).subs(h,1)-R(1,2)*H(1).subs(h,1),-R(1,20))

payload = dict(problem_id='anti-resonance-developmental-signaling-554elife107794', tool='SymPy', verified=True,
               source_sha256='f12f3c5f6de7d3003aaf06128421647abad6a2e74e74a0b0e1d2e712b30e4006', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
