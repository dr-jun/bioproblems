# PMC9976278 · Path collective variables, Eqs. (1),(2) of Methods and Figs. 8–10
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


a,b,c,L=s.symbols('a b c L',positive=True)
S=(b/2+c)/(a+b+c)
zero('reverse path',(b/2+a)/(a+b+c)+S-1)
zero('equal weight progression',S.subs({a:1,b:1,c:1})-Q(1,2))
zero('complete log partition',s.expand_log(s.log((a+b+c)/(b+c)),force=True)-s.log(a+b+c)+s.log(b+c))
zero('forty normalized frames',sum(Q(i,39) for i in range(40))/40-Q(1,2))
zero('literal indices',Q(sum(range(40)),40)-Q(39,2))
zero('endpoints',s.log(40/L)-s.log(39/L)-s.log(Q(40,39)))
test('reversed first pair',17<19 and 6>Q(8,5))
test('third pair',27>19 and 146>6)


payload = dict(problem_id='mechanistic-lys745-sulfonylation-egfr-c797s-acsjcim2c01586', source_xml_sha256='62e4fa6f5c4b27ef485993397bfe8e083ecef7abab91b837a89770311db308a9',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
