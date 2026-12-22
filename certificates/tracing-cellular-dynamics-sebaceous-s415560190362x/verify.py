# PMC6978139 · Figs. 2–5, Supplementary Theory §§1.1–1.6 (1)–(3), 2.1, 3.1
# https://pmc-oa-opendata.s3.amazonaws.com/PMC6978139.1/PMC6978139.1.xml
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

x,y,p,t,L,z=s.symbols('x y p t L z',positive=True)
J=L*(p*x*x+(1-p)*y-x)
eq('master initial inflow without exits', (J+L*x).subs({x:1,y:1}),L)
eq('conservative on all states', J.subs({x:1,y:1}))
eq('net growth coefficient',s.diff(J,x).subs(x,1),L*(2*p-1))
u=L*t/2
F=1-(1-z)/(1+u*(1-z))
eq('critical initial',F.subs(t,0),z)
eq('critical backward equation',s.diff(F,t),L*(F-1)**2/2)
eq('critical survival',1-F.subs(z,0),1/(1+u))
eq('critical conditional mean',s.diff(F,z).subs(z,1)/(1-F.subs(z,0)),1+u)
# For p != 1/2 use odds with r=(2p-1)L
v=1-p
E=s.exp((p-v)*L*t)
G=(v*(1-z)*E-(v-p*z))/(p*(1-z)*E-(v-p*z))
eq('general initial',G.subs(t,0),z)
eq('general backward equation',s.factor(s.diff(G,t)-L*(p*G**2-G+v)))
eq('balanced limit',s.limit(G,p,R(1,2)),F)
eq('division only',G.subs(p,1),z/(z+(1-z)*s.exp(L*t)))
eq('loss only',G.subs(p,0),1-(1-z)*s.exp(-L*t))
eq('11 founders mean',s.diff(G**11,z).subs(z,1),11*E)
eq('11 founders variance',s.diff(G**11,z,2).subs(z,1)+11*E-121*E**2,11*E*(E-1)/(2*p-1))
H=(x-1)*(y-1)*(x-y)**2
for a,h in [('first',H.subs(x,1)),('second',H.subs(y,1)),('sum',H.subs(y,x))]:
    eq('hidden dependence '+a,h)
eq('nonzero change at pair (2,2)',s.expand(H).coeff(x,2).coeff(y,2),-2)
for name,b,r in [('wild type',R(79,100),R(2,5)),('KRAS adult',R(73,100),R(11,50))]:
    eq(name+' joint exit intensity',r*b+r*(1-b),r)
    test(name+' exponential mean wait differs from half-time',s.log(2)/r<1/r,1/r)

payload=dict(problem_id='tracing-cellular-dynamics-sebaceous-s415560190362x', tool='SymPy', verified=True,
             source_sha256='ad1590657fb2cea023a8b45a329ed6665f10088f2436f7ded15ab146f9d03e94',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
