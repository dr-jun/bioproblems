# PMC9931437 · Eqs. (1)–(7), Fig. 1, copeptin and aldosterone turnover models · https://pmc.ncbi.nlm.nih.gov/articles/PMC9931437/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,b,k,c,t,u,V,d,x=s.symbols('a b k c t u V d x',positive=True)
y=k/a+(x-k/a)*s.exp(-a*t)
check('single response',s.diff(y,t)+a*y,k)
check('single initial',y.subs(t,0),x)
check('volume scale',(c*k/(a*c*V)),k/(a*V))
check('reference shift',k*s.exp(b*d)*s.exp(b*(x-u-d)),k*s.exp(b*(x-u)))
H=1-(b*s.exp(-a*t)-a*s.exp(-b*t))/(b-a)
check('upstream step',s.diff(H,t)+b*H,b*(1-s.exp(-a*t)))
check('zero slope',s.diff(H,t).subs(t,0))
check('label ambiguity',H,H.xreplace({a:b,b:a}))
check('coincident poles',s.limit(H,b,a),1-(1+a*t)*s.exp(-a*t))
check('initial curvature',s.diff(H,t,2).subs(t,0),a*b)
check('doubling',s.exp(a*s.log(2)/a),2)

payload = dict(problem_id='semimechanistic-modeling-copeptin-aldo-01002psp412891', tool='SymPy', verified=True,
               source_sha256='296f0dceed04dabf6f8ec546a2932dab1d29e42ea68255cf13e107d57b3c4cd5', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
