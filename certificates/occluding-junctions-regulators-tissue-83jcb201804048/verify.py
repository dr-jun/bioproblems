# PMC6279375 · Fig. 8, Fig. S5G, mechanical model (1)–(2) · https://pmc.ncbi.nlm.nih.gov/articles/PMC6279375/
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

a,t,k,b,m=s.symbols('a t k b m',positive=True)
d=a*(1-s.exp(-t/k))
check('dynamics',k*d.diff(t)+d,a)
check('initial speed',d.diff(t).subs(t,0),a/k)
check('step ratio',d.subs(t,2*t)/d,1+s.exp(-t/k))
check('asymptote from pair',d**2/(2*d-d.subs(t,2*t)),a)
check('third value recurrence',d.subs(t,3*t),d*(1+s.exp(-t/k)+s.exp(-2*t/k)))
check('doubling curvature',d.subs(t,2*t)**2-d*d.subs(t,4*t),a**2*s.exp(-t/k)*(1-s.exp(-t/k))**3*(1+s.exp(-t/k)))
check('power law identity',s.simplify((b*(2*t)**m)**2-b*t**m*b*(4*t)**m))

payload = dict(problem_id='occluding-junctions-regulators-tissue-83jcb201804048', tool='SymPy', verified=True,
               source_sha256='5d4bab11657f09f45cdf32fbf2ef3ec061e06f957fb2e47280182e66f7cd6189', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
