# PMC10550115 · Figs. 1D–F, 3D, 4, Mathematical modelling and clone-size distributions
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


u,b,r,t,k,x=s.symbols('u b r t k x',positive=True)
y=r*b/(2-b+r*b)
zero('solve fraction',y.subs(b,2*x/(r*(1-x)+x))-x)
zero('equal proliferation',y.subs(r,1)-b/2)
zero('model six',y.subs({r:1,b:Q(1,5)})-Q(1,10))
zero('different origin',y.subs({r:Q(1,3),b:Q(1,2)})-Q(1,10))
n=s.Symbol('n',integer=True,nonnegative=True)
zero('division mean',s.summation(n*(k*t)**n*s.exp(-k*t)/s.factorial(n),(n,0,s.oo))-k*t)
zero('growth',s.summation(2**n*(k*t)**n*s.exp(-k*t)/s.factorial(n),(n,0,s.oo))-s.exp(k*t))
zero('mixed',Q(107,1000)/Q(1,5)-Q(107,200))


payload = dict(problem_id='lineage-tracing-identifies-heterogeneous-hep-nalpbio3002315', source_xml_sha256='0960c7d4f97997557089993e4e68cca0348e10d07873a8b8108ed4bb9b74aa9f',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
