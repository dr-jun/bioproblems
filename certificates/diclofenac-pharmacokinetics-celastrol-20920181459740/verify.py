"""Reproducible checks for PMC6130456 · Transport studies Papp equation, pharmacokinetic table and Fig. 3."""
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


A,t,C,B,F,K,D,u,v=s.symbols('A t C B F K D u v',positive=True)
zero('direction ratio',(B/(t*A*C))/(u/(t*A*C))-B/u)
zero('exposure invariance',(u*F)*D/(u*K)-F*D/K)
zero('apparent clearance',D/(F*D/K)-K/F)
for name,ba,ab,pg in [('control',1640,526,312),('diclofenac',1880,413,455),('verapamil',1060,1210,114)]:
    x=Q(ba,ab)
    check(name+' printed direction',(abs(100*x-pg)<Q(1,2))==(name!='verapamil'),x)
check('inverse verapamil matches',abs(100*Q(121,106)-114)<Q(1,2))
check('rounding excludes printed verapamil',Q(1065,1205)<Q(1135,1000))
for label,a,b in [('peak',4125,6693),('finite AUC',45133,76584),('AUC∞',46230,80460)]:
    check(label,a<b,Q(a,b))
x=Q(46230,80460)
zero('lower bioavailability',(x/2)/Q(1,2)-x)
zero('higher clearance',1/(1/x)-x)
check('apparent CL ratio',Q(227,129)>1,Q(227,129))
# Two-group equal-size one-way ANOVA, df 1 and 10. For F(1,10)
# the upper probability is 1 - (315/128) int_0^z (1-u^2)^4 du, z=sqrt(F/(10+F)).
z=s.symbols("z",real=True)
G=Q(315,128)*(z-4*z**3/3+6*z**5/5-4*z**7/7+z**9/9)
zero("tail density",s.diff(G,z)-Q(315,128)*(1-z**2)**4)
zero("normalization",G.subs(z,1)-1)
def prob(f):
    return 1-G.subs(z,s.sqrt(f/(10+f)))
for tag,a,b,c,d,lo,hi in [
    ('tmax table',605,768,112,115,29000,36000),
    ('tmax text',605,782,112,115,20000,25000),
    ('cmax',6693,4125,1028,806,690,730),
    ('half life',782,593,131,127,26000,33000),
    ('AUCt',76584,45133,16361,11088,2800,3100),
    ('AUCinf',80460,46230,19011,12071,3800,4100),
    ('CL',129,227,15,31,24,61)]:
    small=Q(24*(abs(a-b)-1)**2,(2*c+1)**2+(2*d+1)**2)
    large=Q(24*(abs(a-b)+1)**2,(2*c-1)**2+(2*d-1)**2)
    check(tag+' rounding lower',prob(large)>Q(lo,10**6),s.N(prob(large),9))
    check(tag+' rounding upper',prob(small)<Q(hi,10**6),s.N(prob(small),9))
for a,b,c,d in [(9,12,2,3)]:
    check('lambda uncertain at table precision',prob(Q(24*2**2,5**2+7**2))>Q(1,20)>prob(Q(24*4**2,3**2+5**2)))


payload = dict(problem_id='diclofenac-pharmacokinetics-celastrol-20920181459740', source_xml_sha256='7b82e044a7cb14fe773738030711dc92c79da89917a04717300a7c466e2ac8c1',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
