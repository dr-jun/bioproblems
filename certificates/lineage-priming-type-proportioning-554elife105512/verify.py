# PMC13186565 · Figure 1A–C, Equations 1–3, Appendix 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13186565/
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

m,r,t,C=s.symbols('mu R t C',real=True)
a,b,k=s.symbols('sigma beta k',positive=True)
def F(z):return (1+s.erf(z/s.sqrt(2)))/2
z=(C-b*t-r)/a
P=F(z)
check('threshold',P.subs(t,(C-r)/b),R(1,2))
check('derivative',s.diff(P,t),-b*s.exp(-z**2/2)/(s.sqrt(2*s.pi)*a))
check('second derivative',s.simplify(s.diff(P,t,2)+z*b*b*s.exp(-z**2/2)/(s.sqrt(2*s.pi)*a*a)))
check('constant independent noise',F((m-r)/a).diff(t))
check('scale invariance',F(k*(C-b*t-r)/(k*a)),P)
check('mean absorption',F(((C+m)-b*t-r)/a),F((C-b*t-(r-m))/a))
check('complement',F(z)+F(-z),1)
check('tails below',s.limit(F(t),t,-s.oo))
check('tails above',s.limit(F(t),t,s.oo),1)
check('zero variance left limit',s.limit(F(k/a),a,0,dir='+'),1)
check('zero variance right limit',s.limit(F(-k/a),a,0,dir='+'))

payload = dict(problem_id='lineage-priming-type-proportioning-554elife105512', tool='SymPy', verified=True,
               source_sha256='42e643c62f6defe855a478debdbfdd7615e51f2dd1f0cb7b3c62d2d2dfe647ad', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
