"""Independent mathematical checks. PMC7883871, Figs. 3–5, supplement p. 1, Cancer Module."""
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

g,K,a,b,T,R,U,H,D,x,C=s.symbols('g K a b T R U H D x C',positive=True)
v=T**2/((T+a*C)*(T+b*R))
same('effector elasticity',s.diff(v,T)*T/v,a*C/(T+a*C)+b*R/(T+b*R))
same('regulator elasticity',s.diff(v,R)*R/v,-b*R/(T+b*R))
same('shared scale',v.subs({T:T*x,C:C*x,R:R*x}),v)
F=g*s.log(K/C)-D-H*v
same('instantaneous benefit',F.subs(H,H+U)-F,-U*v)
same('capacity nullcline',F.subs(K,C*s.exp((D+H*v)/g)),0)
same('response not incremental',Q(7,10)-Q(6,10),Q(1,10))
check('reverse benefit order',Q(7,10)-Q(6,10)<Q(6,10)-Q(1,10))
aucs=[631,659,570,507,554]
check('five AUC ordering',sorted(range(5),key=aucs.__getitem__,reverse=True)==[1,0,2,4,3])
same('top gap',max(aucs)-sorted(aucs)[-2],28)

report = dict(problem_id="quantitative-systems-pharmacology-mode-jitc2020002100", tool="sympy-"+s.__version__, verified=True,
              source_sha256="2221958b89601b910d15d612f42d710a59875314c30cb17a488a4697ade3a5e9", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
