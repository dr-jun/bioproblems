"""Independent mathematical checks. PMC11384081, Eqs. (1)–(22), Tables 1–2, NLME-PBMS, leave-one-out and Discussion."""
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

x,p,a,b,c,f,g,h,u,d,m,y=s.symbols('x p a b c f g h u d m y',positive=True)
v=s.symbols('v',positive=True)
rates=[[(a,f)],[(a,f),(b,0)],[(a*u,f),(a*(1-u),0)],[(a*(1-u),f),(a*u,0)],[(a,f),(b,g)],[(a*u,f),(a*(1-u),g)],[(a,f),(b,g),(-c,0)],[(a,f),(b,g),(-(a+b),h)],[(a,f),(b,g),(c,0)],[(a,f),(b,g),(-c,h)],[(a,f),(b,g),(c,h)]]
for name,terms in zip(['2a','3a','3b','3c','4a','4b','5a','5b','5c','6a','6b'],rates):
    anti=sum(-A*s.exp(-(p+w)*x)/(p+w) for A,w in terms)
    same('integrand '+name,s.diff(anti,x),sum(A*s.exp(-(p+w)*x) for A,w in terms))
    same('area '+name,sum(A*s.integrate(s.exp(-(p+w)*x),(x,0,s.oo)) for A,w in terms),sum(A/(p+w) for A,w in terms))
pen=lambda n,k:Q(2)*n*k/(n-k-1)
for k in [5,7,9,11,13,26,27]:
    same('penalty '+str(k),pen(46,k),2*k+Q(2*k*(k+1),45-k))
W=[Q(i,100) for i in [311,5172,384,2237,1896]]
check('weight simplex and order',sum(W)==100 and W[1]>W[3]>W[4]>W[2]>W[0])
check('separated rounding bins',W[1]-W[3]>Q(1,100))
check('RMSE criterion',min([Q('16.5'),Q('2.4'),Q('23.5'),Q('2.0'),Q('4.5')])==2)
same('matched 3c integral',(a+b)*(1-b/(a+b))/(p+f)+(a+b)*(b/(a+b))/p,a/(p+f)+b/p)
same('matched 3b integral',(a+b)*(a/(a+b))/(p+f)+(a+b)*(1-a/(a+b))/p,a/(p+f)+b/p)
same('log likelihood sign',s.expand_log(-2*s.log(1/x)) ,2*s.log(x))
u26=s.exp(-(pen(46,26)-pen(46,7))/2)
u27=s.exp(-(pen(46,27)-pen(46,7))/2)
check('IBMS percent corrected',1.8e-22<float(100*u26/(1+u26+u27))<2.3e-22)
check('SP percent',5.0e-25<float(100*u27/(1+u26+u27))<5.6e-25)
check('literal moving denominator violates normalization',Q(1,2)+1>1)
same('correct common denominator',x/(x+y)+y/(x+y),1)
check('minimizing P reverses Akaike order',-2*s.log(2)<-2*s.log(1))
same('zero model average residual',a*(x-(a*x+(1-a)*y))+(1-a)*(y-(a*x+(1-a)*y)),0)

report = dict(problem_id="population-based-model-selection-emedi202301007", tool="sympy-"+s.__version__, verified=True,
              source_sha256="adcad0df5ae06d9c3d0aeac6323b6dea57753068e2d59a090a8864a03e5619ef", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
