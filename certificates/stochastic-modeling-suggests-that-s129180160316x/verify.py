# PMC4982223 · Eqs. (2)–(7), (15)–(25), Figs. 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4982223/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, expected=0):
    difference = s.factor(value - expected)
    if difference != 0:
        raise AssertionError((name, difference))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

d,t,sig,mu,x,c,v=s.symbols('d t sig mu x c v', positive=True)
m=mu+(x-mu)*s.exp(-d*t)
V=sig**2*(1-s.exp(-2*d*t))/(2*d)
check("Eq. 5 drift",s.diff(m,t),d*(mu-m))
check("Eq. 5 variance",s.diff(V,t),sig**2-2*d*V)
check("deterministic limit",V.subs(sig,0))
check("Cantelli quadratic expectation", (v+(v/c)**2)/(c+v/c)**2,v/(v+c**2))
check("two-point extremal mean",v/(v+c**2)*(-c)+c**2/(v+c**2)*v/c)
check("two-point extremal variance",v/(v+c**2)*c**2+c**2/(v+c**2)*(v/c)**2,v)
for center in [7,8,9]:
    check("symmetric pair at "+str(center),R(sum(1 for y in [center-2,center+2] if y>8),2),R(1,2))
    check("mean preserved "+str(center),R((center-2)+(center+2),20),R(center,10))

payload = dict(problem_id='stochastic-modeling-suggests-that-s129180160316x', tool='SymPy', verified=True,
               source_sha256='a3a1e4c8bf4e1592d10ddd19666367fd0c25500bb4f9f261e237171ed4886e15', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
