# PMC5238771 · Pharmacokinetic studies, Fig 4, Table 2 and two exponential fits · https://pmc-oa-opendata.s3.amazonaws.com/PMC5238771.1/PMC5238771.1.xml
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

A,B,a,b=s.symbols("A B a b",positive=True)
q=(A*b+B*a)/(A+B)
u=a*b/q
v=a+b-q-u
check("micro transfer",v,A*B*(a-b)**2/((A+B)*(A*b+B*a)))
check("central slope",-(u+v)*(A+B),-a*A-b*B)
z,t=s.symbols("z t",positive=True)
check("Laplace transform", (A+B)*(z+q)/((z+u+v)*(z+q)-v*q),A/(z+a)+B/(z+b))
check("infinite area",s.integrate(A*s.exp(-a*t)+B*s.exp(-b*t),(t,0,s.oo)),A/a+B/b)
check("printed infinite area",R('39.983')+R('1.247')/R('.001'),R('1286.983'))
check("product gap",R('.0475')*R('.0375')-R('1.0005')*R('.0015'),R('.0002805'))
check("sum gap",R('.0475')+R('.9205')+R('.0375')-R('1.0005')-R('.0015'),R('.0035'))
assert R('39.9825')/R('1.0005')+R('1.2465')/R('.0015')>R('851.4625')

payload = dict(problem_id='radiosynthesis-pharmacokinetics-18f-fl-2147otts110281', tool='SymPy', verified=True,
               source_sha256='e93f83d7ff1f1400bf2d2274401e04ccc052d2b4b5516ade5fe2ee9d58366c28', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
