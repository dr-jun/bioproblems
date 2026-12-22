# PMC8464812 · Methods, protection indices, Results AIC and Fig. 2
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


a,b,c,t,x,y,z=s.symbols('a b c t x y z',real=True)
cost=lambda w:a*w**2-2*b*w+c
zero('origin regression',cost(t)-cost(b/a)-a*(t-b/a)**2)
zero('normal equation',s.diff(cost(t),t).subs(t,b/a))
zero('index rescaling',1-(z*x)/(z*y)-(1-x/y))
zero('AIC gap',Q('-61.90')-Q('-66.32')-Q('4.42'))
test('AIC relative support',9<s.exp(Q('2.21'))<10)
zero('complete reduction residual',1-Q('0.938')-Q(31,500))
zero('alternative path',t*x+(Q('0.938')-t)*x-Q('0.938')*x)
zero('identical observation different interventions',(t*x+(Q('0.938')-t)*z).subs(x,z)-Q('0.938')*z)
zero('intervention derivative',s.diff(t*x+(Q('0.938')-t)*z,x)-t)
zero('intercept fit residual',cost((b-x*y)/a)-cost(b/a)-x**2*y**2/a)


payload = dict(problem_id='regression-modeling-antioxidant-nephro-antiox10091355', source_xml_sha256='6102dc46370caef37158784abd2fa69bbfcae861eba02654660777fdec1b773b',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
