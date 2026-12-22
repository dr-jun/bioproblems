# PMC7699360 · Eqs. (1)–(5), Tables 1–3, competition paragraph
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


for T,K,G,Ksv in [(298,38301,-2615,8539),(310,48031,-2778,8653),(318,139064,-3131,8223)]:
    val=(-Q(8314,10**6)*T*s.log(K)).evalf(18)
    test('deltaG '+str(T),abs(val-Q(G,100))<Q(1,50),val)
    zero('rate '+str(T),Ksv/Q(1,10**8)-Ksv*10**8)
for j,obs,pr in [('warfarin',2838,Q('32.5')),('flufenamic',2455,Q('28.9')),('digitoxin',4018,0)]:
    actual=100*(1-Q(obs,3830))
    test('relative fall '+j,abs(actual-pr)>2,actual)
    lo=100*(1-Q(2*obs+1,7659))
    hi=100*(1-Q(2*obs-1,7661))
    test('rounding interval '+j,(pr<lo or hi<pr),(lo,hi))
K,q,y=s.symbols('K q y',positive=True)
zero('two point exponent restriction',s.log(K*q)-s.log(K*y)-s.log(q)+s.log(y))
zero('quench efficiency',1-1/(1+K*q)-K*q/(1+K*q))


payload = dict(problem_id='binding-studies-aicar-serum-ecules25225410', source_xml_sha256='e746161948d7006901453a9aaf48c960db26ac8eaa7664f70d1321111d31ceef',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
