# PMC3660960 · Pharmacokinetic analysis, Statistical analysis, Table 2 and Figure 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3660960/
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

x,w,y,a,b=s.symbols('x w y a b',positive=True)
scale=lambda v,m:v*(70/m)**R(3,4)
check('weight cancellation',scale(x*w**R(3,4),w),x*70**R(3,4))
check('per kg change for 16-fold weight',scale(1,w)/scale(1,16*w),8)
check('change of reference mass',scale(x,w)*(y/70)**R(3,4),x*(y/w)**R(3,4))
check('separate denominator check',R('11.8')/70,R(59,350))
check('group sizes',29+15,44)
check('simple regression F',42*R(1,4)/(1-R(1,4)),14)
# For two-sided t with df=42, p=1-int_0^abs(r)(1-x^2)^20 dx/int_0^1(...).
u=s.symbols('u')
def area(z):
    return sum((-1)**i*s.binomial(20,i)*z**(2*i+1)/(2*i+1) for i in range(21))
check('antiderivative',s.diff(area(u),u),(1-u*u)**20)
for name,lo in [('age',.55),('weight',.65),('BSA',.67),('height',.66),('LBM',.61),('panel B',.25)]:
    r=R(str(lo))-R('.005')
    check(name+' p below 0.001 including rounding',int(bool((1-area(s.sqrt(r))/area(1))<R('.001'))),1)

payload = dict(problem_id='population-pharmacokinetics-sirolimus-013e318286dd3f', tool='SymPy', verified=True,
               source_sha256='2c236a56efc9a3ed75052faf8da13693953d1cd5914a35ef6227b884fb9b4c5c', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
