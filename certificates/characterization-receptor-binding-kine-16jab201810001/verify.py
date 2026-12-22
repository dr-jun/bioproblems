# PMC6262836 · Surface plasmon resonance, Eqs. 1–4, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6262836/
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

a,d,c,r,t,u,B=s.symbols('a d c r t u B',positive=True)
q=a*c+d
equil=r*c/(c+d/a)
bind=equil*(1-s.exp(-q*t))
check('Eq 2',s.diff(bind,t),a*c*(r-bind)-d*bind)
check('Eq 4',equil,a*c*r/q)
check('start',bind.subs(t,0))
check('association limit',s.limit(bind,t,s.oo),equil)
wash=B+(u-B)*s.exp(-d*t)
check('arbitrary start',wash.subs(t,0),u)
check('wash balance',s.diff(wash,t)+d*(wash-B))
check('permanent component',s.limit(wash,t,s.oo),B)
bad=B+u*s.exp(d*t)
check('printed slope residual',s.diff(bad,t)+d*(bad-B),2*d*u*s.exp(d*t))
check('printed gain at half-life',(bad-B).subs(t,s.log(2)/d),2*u)
check('correct loss at half-life',(wash-B).subs(t,s.log(2)/d),(u-B)/2)
check('infer association rate',(q-d)/c,a)
check('infer saturation',equil*q/(q-d),r)

payload = dict(problem_id='characterization-receptor-binding-kine-16jab201810001', tool='SymPy', verified=True,
               source_sha256='104a5f340c903ac38bddf1cc109c3734237a53c64b14b483a6b52b806e9ea844', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
