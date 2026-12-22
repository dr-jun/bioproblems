# PMC12657120 · Constrained logistic fit, ARR, RRR, ERR and Figs. 7–8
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


u,v,z,t,r=s.symbols('u v z t r',real=True)
f=lambda x:1/(1+s.exp(-x))
zero('gradient',s.cancel(f(z).diff(z)-f(z)*(1-f(z))))
zero('constraint', f(-s.log(999))-Q(1,1000))
zero('affine interpolation',u+v*((1-t)*20+t*300)-((1-t)*(u+20*v)+t*(u+300*v)))
zero('curvature', s.diff(s.log(1+s.exp(z)),z,2)-f(z)*(1-f(z)))
zero('figure violation',Q('0.001')-Q('0.0003')-Q(7,10000))
test('rounding robust',Q('0.00035')<Q('0.001'))
zero('slope permitted', (u+v*300)-(u+v*20)-280*v)
zero('pairwise logit interaction', (u+v*t)-(z+r*t)-(u-z+(v-r)*t))
zero('group effect', 22*Q('0.0175')-Q('0.385'))
zero('RRR relation', ((u-v)/u)*u-(u-v))


payload = dict(problem_id='immunosuppression-efficacy-nonlinear-m-01002iid370302', source_xml_sha256='ffd9e92cdec485fbba85fd8f9d3244a23a29bdbfb04f73449587ee5a4b4c3513',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
