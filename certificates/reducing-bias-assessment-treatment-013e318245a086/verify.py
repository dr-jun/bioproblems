# PMC3361681 · Statistical Analyses, latent probit equations, Tables 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3361681/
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

a,c,n,u,v,x,y=s.symbols('a c n u v x y')
check('instrumental treatment contrast',(a+c)-a,c)
check('outcome contrast',(a*u+c*y+n*v)-(a*u+c*x+n*v),c*(y-x))
check('population free endpoints length',(c*(y-x)+a*u+n*(1-v))-(c*(y-x)+a*(u-1)-n*v),a+n)
for off in [-1,1]:
    check('same observations '+str(off),R(1,4)*R(1,2)+R(1,2)*R(1,2)+R(1,4)*R(1,2),R(1,2))
    check('hidden ATE '+str(off),R(1,4)*(R(1,2)-(1-off)/s.Integer(2))+R(1,4)*((1+off)/s.Integer(2)-R(1,2)),R(off,4))
check('printed interval width',R(13-108,100),-R(95,100))
check('minimal single leading digit restoration',s.ceiling(R(111-13,100)),1)

payload = dict(problem_id='reducing-bias-assessment-treatment-013e318245a086', tool='SymPy', verified=True,
               source_sha256='25e85019561b97729806e003f09221d293ebda783db4a4174d351ffe092ef4ee', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
