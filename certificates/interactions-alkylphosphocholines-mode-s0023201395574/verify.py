# PMC3682106 · Eqs. (1)–(4), Table 2 and Fig. 12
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


n,u,a=s.symbols('n u a',positive=True)
V=Q('27.4')+Q('26.9')*n
L=Q('1.5')+Q('1.265')*n
P=V/(a*L)
zero('slope',s.diff(P,n)*a*L**2-(Q('26.9')*Q('1.5')-Q('27.4')*Q('1.265')))
for name,N,l,v in [('HePC',16,'20.475','430.9'),('OcPC',18,'23.005','484.7'),('ErPC',22,'24.400','582.9')]:
    calc=Q(v)/(Q('71.7')*Q(l))
    test('shape '+name,0<calc<Q(1,3),calc)
    test('printed length with C count '+name,L.subs(n,N)!=Q(l),L.subs(n,N))
    test('printed volume with C count '+name,V.subs(n,N)!=Q(v),V.subs(n,N))
    if N!=22:
        zero(name+' CH2 count volume',V.subs(n,N-1)-Q(v))
        zero(name+' CH2 count length',L.subs(n,N-1)-Q(l))
zero('signed balance',s.integrate(2*u-1,(u,0,1)))


payload = dict(problem_id='interactions-alkylphosphocholines-mode-s0023201395574', source_xml_sha256='c315bc0a14a871cc3747952a081c6035ce00dee445fd6b9a44c386bb4aba0b82',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
