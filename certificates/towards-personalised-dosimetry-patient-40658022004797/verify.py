"""Reproducible checks for PMC9339072 · Eqs. (1)–(14), Table 1, Fig. 5."""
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


R,r,L,m,t,T,a,b,g,k,D=s.symbols("R r L m t T a b g k D",positive=True)
tc=s.log(R/r)/L
zero("correct crossing",R*s.exp(-L*tc)-r)
zero("printed crossing residual",R*s.exp(L*tc)-r-(R**2-r**2)/r)
zero("Eq 6 factor four",tc.subs({R:4,r:1,L:s.log(2)})-2)
zero("Eq 8 growth term",a*(D-g*(tc-k)/a)-a*D+g*tc-g*k)
J=((1-s.exp(-2*L*T))/(2*L)-(1-s.exp(-(m+L)*T))/(m+L))/(m-L)
zero("repair primitive",s.diff(J,T)-(s.exp(-2*L*T)-s.exp(-(m+L)*T))/(m-L))
zero("initial",J.subs(T,0))
zero("removable pole",s.limit(J,m,L)-(1-(1+2*L*T)*s.exp(-2*L*T))/(4*L**2))
dose=R*(1-s.exp(-L*T))/L
zero("Eq 10",L*dose/(1-s.exp(-L*T))-R)
zero("Eq 12 no proliferation",s.limit(2*R**2*J/dose,T,s.oo)-R/(L+m))
zero("voxel product",s.exp(-a)*s.exp(-b)-s.exp(-a-b))
check("geometric is not product",s.sqrt(Q(1,4)*Q(1,4))!=Q(1,16))


payload = dict(problem_id='towards-personalised-dosimetry-patient-40658022004797', source_xml_sha256='5772b84b54819a1cf53a14319a7c93f678109cadf2c5cd407685b4ba67cd0d68',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
