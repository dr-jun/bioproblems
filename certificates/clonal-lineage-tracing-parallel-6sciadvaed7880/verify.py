# PMC13644795 · Fig 5F and diversity score, 30 principal components, peak entropy · https://pmc-oa-opendata.s3.amazonaws.com/PMC13644795.1/PMC13644795.1.xml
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

x,y,a,b,z=s.symbols('x y a b z',positive=True)
check("pooling",a*(x-z)**2+b*(y-z)**2-(a+b)*((a*x+b*y)/(a+b)-z)**2,a*b*(x-y)**2/(a+b))
for pts,D,V in [([-1,1],1,1),([-2,0,0,2],1,2),([0],0,0)]:
    check("distance "+str(pts),sum(map(abs,pts))*R(1,len(pts)),D)
    check("variance "+str(pts),sum(i*i for i in pts)*R(1,len(pts)),V)
p=s.symbols('p',positive=True)
H=-p*s.log(p)-(1-p)*s.log(1-p)
check("peak",H.subs(p,R(1,2)),s.log(2))
check("entropy concavity",H.diff(p,2),-1/(p*(1-p)))

payload = dict(problem_id='clonal-lineage-tracing-parallel-6sciadvaed7880', tool='SymPy', verified=True,
               source_sha256='b6eb3a94ccaa2c9f551db51df525bdc3016b8a355f1a0c4f3cf3a7e4993fed6f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
