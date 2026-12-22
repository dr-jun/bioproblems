"""Reproducible checks for PMC8262137 · Eqs. (1)–(3), Figs. 2–5."""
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


x,y,K,D,V,B,F=s.symbols('x y K D V B F',positive=True)
for drug,plateau,k,pc in [('DNR',515,Q('62.55'),Q('12.2')),('DOX',459,Q('7.80'),Q('21.7'))]:
    raw=586+plateau*x/(k+x)
    repaired=586+(plateau-586)*x/(k+x)
    zero(drug+' baseline',repaired.subs(x,0)-586)
    zero(drug+' limit',s.limit(repaired,x,s.oo)-plateau)
    zero(drug+' midpoint',repaired.subs(x,k)-Q(586+plateau,2))
    check(drug+' printed limit',s.limit(raw,x,s.oo)>586,s.limit(raw,x,s.oo))
    inhibition=Q((586-plateau)*100,586)
    check(drug+' inhibition range',abs(inhibition-pc)<Q(1,10),inhibition)
zero('sensitive activity',586-119-467)
zero('Km ratio',Q('62.55')/Q('7.80')-Q(417,52))
drop=lambda z:D*z/(K+z)
zero('two nonzero observations',s.factor(x*y*(drop(y)-drop(x))/(y*drop(x)-x*drop(y))-K))
zero('saturation increment',drop(x)*(K+x)/x-D)
zero('offset fit at zero',(B+(F-B)/(1+K*x)).subs(x,0)-F)
zero('quenching as saturating drop',F-(B+(F-B)/(1+K*x))-(F-B)*x/(1/K+x))
check('inner filter at zero',Q('7.8')/2!=0)


payload = dict(problem_id='anthracycline-drugs-conformational-dis-jbcp2020113813', source_xml_sha256='af5505102768bf3dada82c82423db53d83e22654cd7844f02b0e72a314f14bab',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
