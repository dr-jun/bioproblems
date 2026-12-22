# PMC3183248 · Methods Eq 1, in vivo quantification and spectral detection · https://pmc-oa-opendata.s3.amazonaws.com/PMC3183248.1/PMC3183248.1.xml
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

A,B,C,a,b,c,d,k,x,y,u,v=s.symbols('A B C a b c d k x y u v')
R0=(A-B)/C
check('common gain',(k*A-k*B)/(k*C),R0)
check('shared numerator offset',((A+d)-(B+d))/C,R0)
check('finite noise',((A+a)-(B+b))/(C+c)-R0,(a-b-c*R0)/(C+c))
f=lambda t:(a*t+b)/(c*t+d)
check('inversion',(d*f(x)-b)/(a-c*f(x)),x)
check('difference',f(x)-f(y),(a*d-b*c)*(x-y)/((c*x+d)*(c*y+d)))
check('singular',f(x).subs({a:2*c,b:2*d}),2)
check('common affine offset',((k*A+u)-(k*B+u))/(k*C+u)-R0,-u*R0/(k*C+u))

payload = dict(problem_id='vivo-quantification-photosensitizer-fl-s101030110888z', tool='SymPy', verified=True,
               source_sha256='335bd37f18160f4fcf19d2cb6c31cd190c0ff6ce43fceb1b5dc84b80fff8f60f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
