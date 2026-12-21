# PMC4154298, Mathematical modelling of cell-fate adoption dynamics and Supplementary Fig. S5A–E
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

t,a,b,h,x,y,p,q=sy.symbols('t a b h x y p q',positive=True)
P=x*sy.exp(-a*t)
for rate,D in [(b,y*sy.exp(-b*t)+a*x*(sy.exp(-a*t)-sy.exp(-b*t))/(b-a)),(a,(y+a*x*t)*sy.exp(-a*t))]:
    verify('differentiating cohort '+str(rate),D.subs(t,0)==y and sy.simplify(sy.diff(D,t)-a*P+rate*D)==0,D)
    C=x+y-P-D
    verify('committed flux '+str(rate),sy.simplify(sy.diff(C,t)-rate*D)==0,C)
bad=a*x*t*sy.exp(-a*t)/2
verify('S5B factor two',sy.diff(bad,t).subs(t,0)==a*x/2,sy.diff(bad,t).subs(t,0))
bad2=(a*P/(b-a)+(y-a*x/(b-a))*sy.exp(-a*t))
verify('wrong exponent test',sy.simplify(bad2.subs({a:1,b:2,x:1,y:0}))==0,'zero instead of positive')
verify('negative apparent fate increment',-R(2,1)/(2-1)*R(1,4)<0,-R(1,2))

payload = dict(problem_id='interplay-extracellular-signalling-dyn-242bio20148409', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "2fb26b49f02ad217c9eb4d8bc41423ba25d7d42050bfc2665bdf8d3020770f18"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
