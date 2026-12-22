# PMC9608908 · Eqs. (1)–(4), Results 3.2, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9608908/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

p,t,a,b,d,v,r=s.symbols('p t a b d v r',positive=True)
for n in [12,13]:
    X=d/v*(1+p*t/n)**(-n)/(p+r)
    check('area '+str(n),X.subs(p,0),d/(v*r))
    check('first moment '+str(n),-s.diff(X,p).subs(p,0)/X.subs(p,0),t+1/r)
    check('variance '+str(n),s.diff(s.log(X),p,2).subs(p,0),t**2/n+1/r**2)
check('early MTT',R('1.9')*R('.27'),R('.513'))
check('late MTT',R('1.9')*R('.45'),R('.855'))
for g in [1,R(4,5),R(34,100)]:
 for f in [1,R(3,5)]:
    check(f'exposure ratio {g} {f}',(d/(g*f*a))/(d/a),1/(g*f))
check('kernel difference',s.integrate(a*s.exp(-a*p),(p,0,s.oo)),1)

payload = dict(problem_id='laparoscopic-sleeve-gastrectomy-pharma-eutics14101986', tool='SymPy', verified=True,
               source_sha256='1b7ae3318058c590966d50d084fe2bcc4c55d39f6cbf27619a4c97adc48994c3', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
