"""Independent mathematical checks. PMC11385303, Methods, covariate selection, Tables 1–3, final PopPK model and Discussion."""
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

k,a,d,t,v,h,r=s.symbols('k a d t v h r',positive=True)
C=d*a*(s.exp(-k*t)-s.exp(-a*t))/(v*(a-k))
same('central compartment',s.diff(C,t)+k*C,a*d*s.exp(-a*t)/v)
same('zero initial',C.subs(t,0),0)
same('equal rates',s.limit(C,a,k),d*k*t*s.exp(-k*t)/v)
same('area',d*a/(v*(a-k))*(1/k-1/a),d/(k*v))
same('terminal slow-rate ratio',s.simplify(C.subs({a:k,k:a,v:k*v/a},simultaneous=True)),C)
same('single trough compatibility',d*a/(v*(a-k))*(1/(s.exp(k*h)-1)-1/(s.exp(a*h)-1)),d*a*(s.exp(a*h)-s.exp(k*h))/(v*(a-k)*(s.exp(k*h)-1)*(s.exp(a*h)-1)))
same('clearance elasticity',t*s.diff((t/Q('22.1'))**(-Q(188,1000)),t)/(t/Q('22.1'))**(-Q(188,1000)),-Q('0.188'))
same('elimination-volume elasticity',t*s.diff((t/70)**(-Q(14,10)),t)/(t/70)**(-Q(14,10)),-Q('1.4'))
check('reported absorption contrast',Q('60.15')<100*(Q(354,221)-1)<Q('60.25'))
for df in [2,6]:
    z=Q(15,4)
    tail=s.exp(-z)*sum(z**i/s.factorial(i) for i in range(df//2))
    check('conditional chi-square '+str(df),(tail<Q(1,20)) if df==2 else (tail>Q(1,20)))

report = dict(problem_id="population-pharmacokinetics-tacrolimus-har20241449535", tool="sympy-"+s.__version__, verified=True,
              source_sha256="a22261c33a8caa368307a2a8827dbc88599c542d1d9e9679ce30cd5d187aff11", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
