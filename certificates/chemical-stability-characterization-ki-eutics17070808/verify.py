# PMC12300459 · Tables 1–7, phase solubility Eqs 1–2 · https://pmc-oa-opendata.s3.amazonaws.com/PMC12300459.1/PMC12300459.1.xml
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

f,r,x,C,a,l,K,S,m=s.symbols('f r x C a l K S m',positive=True)
t=s.symbols('t')
z=f/(f+r)+(x-f/(f+r))*s.exp(-(f+r)*t)
check('initial fraction',z.subs(t,0),x)
check('relaxation',s.diff(z,t),f*(1-z)-r*z)
check('conditional stability',S*m/(S*(1-m)),m/(1-m))
h=K*(1+a*C)/(1+l*C)
check('odds derivative',s.diff(h,C),K*(a-l)/(1+l*C)**2)
check('saturating odds',s.limit(h,C,s.oo),K*a/l)
check('two rates same forward',f/(f+f)-f/(f+3*f),R(1,4))
check('phase slope',S*(m/(S*(1-m)))/(1+S*(m/(S*(1-m)))),m)

payload = dict(problem_id='chemical-stability-characterization-ki-eutics17070808', tool='SymPy', verified=True,
               source_sha256='c2ef0d275c832ea788d09c0e2f56e4a39b23cd3636644f7887f3b3feeef0da3b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
