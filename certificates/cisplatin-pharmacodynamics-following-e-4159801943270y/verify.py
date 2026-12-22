# PMC6497642 · Eqs. (2)–(17), Optimizing injection strategies, Figs. 3–5
# https://pmc-oa-opendata.s3.amazonaws.com/PMC6497642.1/PMC6497642.1.xml
import hashlib, json
from pathlib import Path
import sympy as s
R=s.Rational
checks=[]
def eq(label,lhs,rhs=0):
    if s.simplify(lhs-rhs) != 0:
        raise AssertionError((label,lhs,rhs))
    checks.append(dict(name=label,ok=True,value=str(lhs)))
def test(label,prop,value=True):
    if not prop:
        raise AssertionError(label)
    checks.append(dict(name=label,ok=True,value=str(value)))

t,D,r,l,m,k,V,b=s.symbols('t D r l m k V b',positive=True)
pi=s.pi
a=r/(2*s.sqrt(D*t))
z=s.sqrt(l*t)
c=r*s.sqrt(l/D)
heat=m*s.exp(-a*a-z*z)/(4*pi*D*t)**R(3,2)
eq('free-space radial heat equation',s.diff(heat,t)-D*(s.diff(heat,r,2)+2*s.diff(heat,r)/r)+l*heat)
eq('3D integral',s.integrate(4*pi*r*r*heat,(r,0,s.oo)),m*s.exp(-l*t))
printed=m*s.exp(-a*a-z*z)/s.sqrt(4*pi*(D*t)**3)
eq('printed (5) versus normalized',printed/heat,4*pi)
P=s.exp(-c)*s.erfc(a-z)
Q=s.exp(c)*s.erfc(a+z)
eq('corrected (7) time derivative',s.diff(k*m*(P+Q)/(8*pi*D*r),t)/heat,k)
eq('printed (7) derivative mismatch ratio',s.diff(m*(P-Q)/(2*D*r),t)/printed,z/a)
test('r=D=l=t=1 gives twice the required derivative',(z/a).subs({t:1,D:1,l:1,r:1})==2)
eq('infinite time normalized kernel vs (16)',(k*m*2*s.exp(-c)/(8*pi*D*r))/(k*m*s.exp(-c)/(D*r)),1/(4*pi))
J=k*m*s.exp(-l*t)
eq('corrected cumulative-to-rate relation',s.diff(k*m*(1-s.exp(-l*t))/l,t),J)
eq('rate derivative has opposite sign',s.diff(J,t),-l*J)
W=m*l*(s.exp(-b*t)-s.exp(-l*t))/(V*(l-b))
eq('lumped blood ODE (13)',s.diff(W,t)+b*W,l*m*s.exp(-l*t)/V)
eq('coincident rates (14)',s.limit(W,b,l),l*t*m*s.exp(-l*t)/V)
eq('label (15): V matters',s.diff(W,V),-W/V)
eq('Fig 4 to Methods threshold ratio',R(1,2)/R(5,10**8),10**7)
eq('threshold ratio from Fig 5 text',R(273,10**7)/R(654,10**11),R(455000,109))
theta,w,h=s.symbols('theta w h',positive=True)
for n in range(1,7):
    shares=[R(1,n)]*n
    eq(f'{n} equal shares at worst point',sum(shares)*(theta/w+h)*w,theta+h*w)
    eq(f'{n} strict improvement retains margin',sum(shares)*(theta/w+h/2)*w-theta,h*w/2)

payload=dict(problem_id='cisplatin-pharmacodynamics-following-e-4159801943270y', tool='SymPy', verified=True,
             source_sha256='1abc71973c4454157c9abc35a793a33f96b4685de7925295ea4ccf720a8d46d7',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
