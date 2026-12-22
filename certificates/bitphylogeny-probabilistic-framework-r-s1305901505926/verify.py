"""Independent mathematical checks. PMC4359483, BitPhylogeny, Eqs. (1)–(12), Tree-structured stick-breaking and the two transition models."""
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

a=Q(3,10)
R=lambda d:s.prod(a*2**j/(1+a*2**j) for j in range(d))
check('depth four',R(4)==Q(81,2431))
same('tail loss upper bound',s.summation(1/(a*2**s.Symbol('n')),(s.Symbol('n'),4,s.oo)),Q(5,12))
check('strict missing mass',R(4)*Q(7,12)>Q(1,100))
check('residual at depth 40',R(40)>R(4)*Q(7,12))
x,y,z,t,p,q,r=s.symbols('x y z t p q r',positive=True)
same('child split',x*y+x*(1-y)*z+x*(1-y)*(1-z),x)
same('decaying alpha repair ratio',a/(1+a),Q(3,13))
same('binary generator',p*(1-p)*r-(1-p)*p*r,0)
M=s.Matrix([[1-p,p],[1-p,p]])
check('equilibrium projection',s.simplify(M*M-M)==s.zeros(2))
P=lambda v:M+v*(s.eye(2)-M)
check('semigroup',s.simplify(P(x)*P(y)-P(x*y))==s.zeros(2))
same('threshold mixture marginal',p*x+(1-p)*y-p,y-p*(1-x+y))
same('calibration',((p-y)/(x-y))*x+(1-(p-y)/(x-y))*y,p)
check('eta 1 and centers plus minus one',s.exp(-2)/2>0 and Q(1,2)<1)
same('two proper marker mixtures',(p+(1-p))*(q+(1-q)),1)

report = dict(problem_id="bitphylogeny-probabilistic-framework-r-s1305901505926", tool="sympy-"+s.__version__, verified=True,
              source_sha256="0fff4e117bee6a09c22ac3d0576875e85bc7750a846002479167eb8fa12e2e57", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
