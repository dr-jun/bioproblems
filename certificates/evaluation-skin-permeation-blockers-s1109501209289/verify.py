"""Reproducible checks for PMC3825625 · Cases I–III, Eqs. (1)–(21), Tables I–III, Figs. 3–5."""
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


x,y,L,V,B,c,z=s.symbols('x y L V B c z',positive=True)
f=lambda x:x/(1+x)
P=L*f(x)/(1+L*f(y)/V)
i=L*c*f(x)*f(y)/(V+L*f(y))
zero('interface SC',L*(c*f(x)-i)-P*c)
zero('interface VE',V*i/f(y)-P*c)
zero('log derivative',x*s.diff(P,x)/P-1/(1+x))
zero('receiver derivative',y*s.diff(P,y)/P+L*y/((1+y)*(V+(V+L)*y)))
zero('symmetric',P.subs(y,x)-L*V*x/(V+(V+L)*x))
zero('unit ratio',P.subs(x,10*x)/P-10*(1+x)/(1+10*x))
zero('pore slope',x*s.diff(B+L*f(x),x)/(B+L*f(x))-L*x/((1+x)*(B*(1+x)+L*x)))
zero('resistance',1/P*f(x)-1/L-f(y)/V)
J=c*L/(1+L*f(y)/V)
zero('correct inverse',J/(c-J*f(y)/V)-L)
zero('limiting flux',s.limit(J,L,s.oo)-c*V/f(y))
zero('approx error',P-L*x/(1+x)/(1+L*y/V)-L**2*V*x*y**2/((1+x)*(V+L*y)*(V+(V+L)*y)))
for k in [95,94,92,86]:
    a=10**Q(80-k,10)
    check('slope floor '+str(k),1/(1+a)>Q(79,100),s.N(1/(1+a),10))
    for h in (58,66,74,80):
        check('fraction '+str((k,h)),0<f(10**Q(h-k,10))<1,s.N(f(10**Q(h-k,10)),9))
check('low donor limit',Q(12,1000)/180>Q(66,10**6))
check('high donor limit',Q(13,1000)/140<Q(98,10**6))


payload = dict(problem_id='evaluation-skin-permeation-blockers-s1109501209289', source_xml_sha256='6eaaed2bf7ed6f4a9a9005e24117c307c2b1ec939459647fd0da2a1d6d8c4bf5',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
