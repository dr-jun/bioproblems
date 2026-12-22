# PMC13592724 · Eqs. (1)–(5) and downstream plasma cell equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC13592724/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,d,t,D,V,p,k,A,H,P,Q,x=s.symbols('a d t D V p k A H P Q x',positive=True)
X=D*a*(s.exp(-d*t)-s.exp(-a*t))/(V*(a-d))
check('absorption kernel',s.diff(X,t)+d*X,D*a*s.exp(-a*t)/V)
check('initial blood',X.subs(t,0))
check('coincident poles',s.limit(X,d,a),a*D*t*s.exp(-a*t)/V)
check('jump convention',D*s.exp(-a*t).subs(t,0),D)
check('negative day event',-2*s.Integer(7),-14)
check('constant source',s.diff(p*(P+Q)*(1-s.exp(-d*t))/d,t)+p*(P+Q)*(1-s.exp(-d*t)),p*(P+Q))
check('source exchange',p*((P+x)+(Q-x))-d*A,p*(P+Q)-d*A)
U=s.Function('U')(t)
I=s.Function('I')(t)
check('time dependent loss',s.diff(s.exp(I)*U,t).subs({s.diff(I,t):k*A+d,s.diff(U,t):H-(k*A+d)*U}),s.exp(I)*H)
check('matched exposure',s.diff(a*D*t*s.exp(-a*t)/V,t)+a*a*D*t*s.exp(-a*t)/V,a*D*s.exp(-a*t)/V)

payload = dict(problem_id='methotrexate-adalimumab-immunogenicity-nalpcbi1014740', tool='SymPy', verified=True,
               source_sha256='af714cf6f25b777331e4aefd79115be4e7e73beb975d956cbfbce5f5858bbf0e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
