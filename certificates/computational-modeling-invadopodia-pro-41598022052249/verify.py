"""Independent mathematical checks. PMC8786978, Eqs. (29)–(33), Figs. 4 and 7."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

p,q,a,b,c=s.symbols('p q a b c',positive=True)
v=lambda x:(a*x+b)/(x+c)
same('slope switch',s.diff(v(p),p),(a*c-b)/(p+c)**2)
same('frequency coefficient',v(p),a+(b-a*c)/(p+c))
same('strict comparison',(v(q)-v(p))*(q+c)*(p+c),(q-p)*(a*c-b))
for d,t in [(60,140),(120,200),(240,320)]:
    same('cycle '+str(d),d+60+20,t)
    same('duty '+str(d),v(d).subs({a:1,b:0,c:80}),Q(d,t))
same('three phase time mean',(a*p+60*b+20*c)/(p+80),a+(60*(b-a)+20*(c-a))/(p+80))
same('two cycles displacement',(a+b)/(p+q),((a/p)*p+(b/q)*q)/(p+q))
check('path vs displacement',abs(5)+abs(-4)>abs(5-4))

report = dict(problem_id="computational-modeling-invadopodia-pro-41598022052249", tool="sympy-"+s.__version__, verified=True,
              source_sha256="704f329dcd9c6f52e75c6739b3429a7d353c9c6ac9ed2d3008322b5b2f565059", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
