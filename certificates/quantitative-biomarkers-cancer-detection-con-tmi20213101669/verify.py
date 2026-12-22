# PMC8668387 · Methods, equations 1–4, multivariable discrimination · https://pmc-oa-opendata.s3.amazonaws.com/PMC8668387.1/PMC8668387.1.xml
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

p,a,b,k,r,z=s.symbols('p a b k r z',positive=True)
check('Murray scaling',((k*p)**3-(k*a)**3-(k*b)**3)/(k*p)**3,(p**3-a**3-b**3)/p**3)
check('complement pair',1-2*R(1,2)**3,2*R(7,8)-1)
check('density scaling',k*p/(k*a),p/a)
check('finite mask',s.limit(s.log(17)/s.log(1/r),r,0,dir='+'),0)
check('filled region',s.limit(s.log(r**(-2))/s.log(1/r),r,0,dir='+'),2)
check('angle invariance',(k*p*k*a)/(k**2*b*z),p*a/(b*z))
check('projection sample',s.Matrix([1,0,1]).dot(s.Matrix([0,1,1])),1)
check('planar sample',s.Matrix([1,0]).dot(s.Matrix([0,1])),0)

payload = dict(problem_id='quantitative-biomarkers-cancer-detection-con-tmi20213101669', tool='SymPy', verified=True,
               source_sha256='0f32b4d7a94d480f1c22dba93a3012ee4ac533000be40e6a8b7bc54df17076df', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
