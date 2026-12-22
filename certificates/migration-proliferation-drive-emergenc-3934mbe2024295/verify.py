# PMC11556463 · Eqs 1–9 and Fig 2, migration and contact inhibition · https://pmc-oa-opendata.s3.amazonaws.com/PMC11556463.1/PMC11556463.1.xml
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

a,b,c,h,k,x,y=s.symbols("a b c h k x y")
check("cell fate",-(h+k)*a+h*a+k*a)
check("directed pair",h*(y-x)+k*(x-y),(k-h)*(x-y))
check("isolated center",8*(1-R(1,9))*(-1)+8*(1-R(1,9)))
v={(0,0):1,(1,0):1}
def occ(i,j):return v.get((i,j),0)
def around(i,j):return sum(occ(i+u,j+w) for u in range(-1,2) for w in range(-1,2))
grid=range(-2,4)
check("two adjacent cells",sum((1-R(around(i,j),9))*(around(i,j)-9*occ(i,j)) for i in grid for j in grid),R(2,3))
check("symmetric replacement", (h+k)/2*(y-x)+(h+k)/2*(x-y))

payload = dict(problem_id='migration-proliferation-drive-emergenc-3934mbe2024295', tool='SymPy', verified=True,
               source_sha256='e3267d12f1ec1e0dcb499a4d99af622278397c7508df92e844f580fee6e67066', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
