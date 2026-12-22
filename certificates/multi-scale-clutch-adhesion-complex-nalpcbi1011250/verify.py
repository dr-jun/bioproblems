# PMC10393167 · Eqs 1–5 and Table 1, integrin binding and substrate motion · https://pmc-oa-opendata.s3.amazonaws.com/PMC10393167.1/PMC10393167.1.xml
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

a,b,u,v,x,k,h,D,m,n=s.symbols('a b u v x k h D m n',positive=True)
f=a*s.exp(x/u)+b*s.exp(-x/v)
check('slope at zero',s.diff(f,x).subs(x,0),a/u-b/v)
check('strict convexity',s.diff(f,x,2),a*s.exp(x/u)/u**2+b*s.exp(-x/v)/v**2)
check('turning criterion',s.diff(f,x)*s.exp(x/v),a/u*s.exp(x*(1/u+1/v))-b/v)
check('turning scale',u*v/(u+v)*(1/u+1/v),1)
y=k*D/(h+n*k)
check('load conservation',k*(D-n*y),h*y)
check('recruitment',k*(D+m)/(h+(n+1)*k)-y,k*(m-y)/(h+(n+1)*k))
check('rate to lifetime',s.diff(1/f,x),-s.diff(f,x)/f**2)

payload = dict(problem_id='multi-scale-clutch-adhesion-complex-nalpcbi1011250', tool='SymPy', verified=True,
               source_sha256='dc7e9d33ead2e9d2c26920cee6ebdd94a51955797f5094106e29728bdadb5c85', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
