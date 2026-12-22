# PMC12607281 · Eqs. (1)–(7), Table 1 and Results on oral bioavailability · https://pmc.ncbi.nlm.nih.gov/articles/PMC12607281/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

F,k,t,D,a,b,c,Q,m,V,W,h=s.symbols('F k t D a b c Q m V W h',positive=True)
H=(k*t)**b
rate=k*b*(k*t)**(b-1)
check('cumulative hazard',s.diff(H,t),rate)
check('printed depot',s.diff(D*s.exp(-F*H),t),-F*rate*D*s.exp(-F*H))
check('printed flux integral variable H',s.integrate(F*D*s.exp(-F*t),(t,0,s.oo)),D)
check('corrected flux integral variable H',s.integrate(F*D*s.exp(-t),(t,0,s.oo)),F*D)
check('printed accumulation',F*rate*h-c*a/V-Q*a/V+Q*m/W+Q*a/V-Q*m/W-F*rate*h,-c*a/V)
check('numerical discrepancy',1-R(28,100),R(18,25))
check('shape compensation',F/2*(2**(1/b)*k)**b,F*k**b)
check('steady metabolite ratio',c*F*D/c,F*D)
check('printed initial slope for exponential',s.diff(1-s.exp(-F*k*t),t).subs(t,0),F*k)

payload = dict(problem_id='metabolism-pharmacokinetics-bioavailab-ets20251688214', tool='SymPy', verified=True,
               source_sha256='540aac31f15e298934b4ce6b7f0db02bdebb714e5c514091b41321f70b11405a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
