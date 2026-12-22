# PMC7794989 · Fig. 1–2, Methods Eqs. (1)–(5), coupled and uncoupled EMP networks · https://pmc.ncbi.nlm.nih.gov/articles/PMC7794989/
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

p,q,g,l=s.symbols('p q g l',positive=True)
F=lambda x:g*(1+l*x**2)/(1+x**2)
A=p*(1+q*q)-g*(1+l*q*q)
B=q*(1+p*p)-g*(1+l*p*p)
check('asymmetric factor',A-B,(p-q)*(1-p*q+g*l*(p+q)))
check('sum relation',A+B,(p+q)*(1+p*q)-2*g-g*l*((p+q)**2-2*p*q))
check('toggle slope',s.diff(F(p),p),2*g*p*(l-1)/(1+p*p)**2)
d={g:R(26,7),l:R(1,26)}
U=F(p).subs(d)
check('first response',U.subs(p,3),R(1,2))
check('second response',U.subs(p,R(1,2)),3)
z=s.factor(1-s.diff(U,p).subs(p,3)*s.diff(U,p).subs(p,R(1,2)))
assert z>0
check('local determinant',z,R(25,49))
check('middle equation at one',U.subs(p,1)-1,R(13,14))
check('middle equation at two',U.subs(p,2)-2,-R(8,7))
check('stemness given hybrid',R(3,5),R(6,10))
check('hybrid given stemness',R(6,6+9),R(2,5))

payload = dict(problem_id='hybrid-phenotype-stemness-mechanistic-390jcm10010060', tool='SymPy', verified=True,
               source_sha256='63aa73a337c52fc6fe2315f4ada67f961904571044514968a6b43c5b4283c2ef', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
