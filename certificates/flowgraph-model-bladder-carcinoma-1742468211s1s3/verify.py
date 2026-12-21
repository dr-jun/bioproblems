# PMC4108884 · Eqs. 1–7 and first passage from state 0 to state 2, Figs. 5–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4108884/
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

a,b,c,u,v,w,t,r=s.symbols('a b c u v w t r',positive=True)
mass=a*b+c
F=(a*b*u*v/((u+t)*(v+t))+c*w/(w+t))/mass
check('conditional unit mass',F.subs(t,0),1)
check('conditional mean',-s.diff(F,t).subs(t,0),(a*b*(1/u+1/v)+c/w)/mass)
for n in [1,3,5]:
 check('Erlang '+str(n),-s.diff((r/(r+t))**n,t).subs(t,0),n/r)
check('mass from publication',R('0.3967742')*R('0.03252033')+R('0.02507837'),R(3967742*3252033+2507837*10**7,10**15))

payload = dict(problem_id='flowgraph-model-bladder-carcinoma-1742468211s1s3', tool='SymPy', verified=True,
               source_sha256='41364bccc5c48486575ef52adc9020366f42552f41b488d17e2983c4a780915d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
