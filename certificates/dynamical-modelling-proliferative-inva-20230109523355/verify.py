# PMC10312429 · Preprint Methods, shifted Hill functions, RACIPE parameter ranges and z-scores
import json, hashlib
from pathlib import Path
import sympy as s

Q = s.Rational
checks = {}


def test(name, claim, value=True):
    if not claim or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expr):
    test(name, s.simplify(expr) == 0, 0)


x,K,n,l,a,b,g,k=s.symbols('x K n l a b g k',positive=True)
H=(K**n+l*x**n)/(K**n+x**n)
zero('threshold',H.subs(x,K)-(1+l)/2)
zero('regulated derivative',s.diff(H,x)-n*(l-1)*K**n*x**(n-1)/(K**n+x**n)**2)
zero('basal',H.subs(x,0)-1)
zero('identity',H.subs(l,1)-1)
zero('dual normalized input',H/l-(x**n+K**n/l)/(x**n+K**n))
zero('same fold change',H.subs({x:a*x,K:a*K},simultaneous=True)-H)
zero('score invariance',(a*x+b-(a*K+b))/(a*n)-(x-K)/n)
zero('unregulated equilibrium',g-k*g/k)


payload = dict(problem_id='dynamical-modelling-proliferative-inva-20230109523355', source_xml_sha256='e201323607fda19e4f934265732b418e3ec56adaa90526558600e7e926df675e',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
