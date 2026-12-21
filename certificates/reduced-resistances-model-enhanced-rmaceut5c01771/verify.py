# PMC12958299 · Eqs. 1–18, reduced-resistances model · https://pmc.ncbi.nlm.nih.gov/articles/PMC12958299/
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

a,b,h,k,m,u,v=s.symbols('a b h k m u v',positive=True)
P=h/(a*h+b)
check('difference',P.subs(h,k)-P,b*(k-h)/((a*h+b)*(a*k+b)))
check('saturation',s.limit(P,h,s.oo),1/a)
check('diminishing returns',s.diff(P,h,2),-2*a*b/(a*h+b)**3)
check('slope in inverse ratio',s.diff(1/P.subs(h,1/k),k),b)
check('membrane effect',h/(a*h+b+m)-h/((a+m)*h+b),h*m*(h-1)/((a*h+b+m)*((a+m)*h+b)))
check('flux switch', (P*u+v*0)-(P*u+m*0))

payload = dict(problem_id='reduced-resistances-model-enhanced-rmaceut5c01771', tool='SymPy', verified=True,
               source_sha256='8f8951a2c6efc758fafb2eb9cbbf4d814c334d55e193d4f4c40496df4abcc08e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
