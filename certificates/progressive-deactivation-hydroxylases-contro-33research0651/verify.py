"""Reproducible checks for PMC11960303 · Figs. 2–4, Supplementary Method S1 (1)–(9), Tables S1–S2."""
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


o,a,b,x,p,h,e,j,k,w,y=s.symbols('o a b x p h e j k w y',positive=True)
P=o/(o+250/Q(986,100))
F=7*o/(o+90/Q(986,100))
z=F*(h-x)/(h-x+Q(1,10))-Q(2,5)*x/(1+x)
zero('PHD equilibrium',(P*(p-x)-x).subs(x,p*P/(1+P)))
zero('FIH derivative',s.diff(z,x)+F*Q(1,10)/(h-x+Q(1,10))**2+Q(2,5)/(1+x)**2)
zero('FIH left',z.subs(x,0)-F*h/(h+Q(1,10)))
zero('FIH right',z.subs(x,h)+Q(2,5)*h/(1+h))
zero('PHD fraction',s.cancel(P/(1+P))-o/(2*o+250/Q(986,100)))
zero('zero oxygen fully active HIF',Q(2,5)-(Q(1,100)+Q(2,100)/Q(1,100))*Q(40,201))
zero('zero oxygen hydroxylated',Q(1,10000)-Q(8,1000)*Q(1,80))
# First term of (3): denominator in print uses the other form of HIF.
bad=y**4/(x**4+5**4)
good=y**4/(y**4+5**4)
check('unbounded response',bad.subs({x:1,y:10})>1)
zero('correction',1-good-5**4/(y**4+5**4))
for name,U,V in [('PHD',P*(Q(983889,10**5)-Q(306758,10**5)),Q(306758,10**5)),('FIH',z.subs({h:Q(10099,1000),x:Q(1009094,10**5)}),0)]:
    v=(U-V).subs(o,21)
    check(name+' rounded starting residual',0<abs(v)<Q(1,100),s.N(v,10))
for oxygen in [Q(1,5),Q(1,2),Q(3,2),21]:
    check('affinity order '+str(oxygen),0<P.subs(o,oxygen)<F.subs(o,oxygen)/7<1)


payload = dict(problem_id='progressive-deactivation-hydroxylases-contro-33research0651', source_xml_sha256='8282395dfc57d039a4de60f288990fc7a785d7e70b1034a7add16e3fb9510ce6',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
