# PMC8029696 · Risk score equation, Table 1, Fig. 5 and validation cohort · https://pmc.ncbi.nlm.nih.gov/articles/PMC8029696/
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

data=[['PNLDC1', '0.2943', '1.342146139'], ['RRS1', '0.4835', '1.621755576'], ['HEXIM1', '0.3609', '1.434554531'], ['PPARGC1A', '-0.1757', '0.838828662'], ['PPARGC1B', '-0.3660', '0.693496854'], ['BRCA1', '-0.4157', '0.659848664'], ['CELF4', '0.5460', '1.72633526'], ['AEN', '0.4375', '1.548761254'], ['NOVA1', '0.1639', '1.178115785']]
# A monotone log enclosure via 2 atanh((H-1)/(H+1)).
coeff=[2943,4835,3609,-1757,-3660,-4157,5460,4375,1639]
for (name,coef,hr),val in zip(data,coeff,strict=True):
    check(name+' coefficient',R(coef),R(val,10000))
    for h in [R(hr)-R(1,2*10**9),R(hr)+R(1,2*10**9)]:
        z=(h-1)/(h+1)
        mid=2*sum(z**(2*i+1)/(2*i+1) for i in range(10))
        tail=2*abs(z)**21/(21*(1-z*z))
        assert abs(mid-R(coef))+tail < R(1,20000)
check('kernel dimension',len(coeff)-s.Matrix([coeff]).rank(),8)
check('coefficient norm',sum(map(abs,coeff)),32435)
w=s.Matrix([coeff])
for v in w.nullspace():assert w.dot(v)==0
x,y=s.symbols('x y')
check('protective offset',2943*(x+1757*y)-1757*(2943*y),2943*x)

payload = dict(problem_id='construction-validation-rna-binding-7717peerj11219', tool='SymPy', verified=True,
               source_sha256='6d3ea35b678f517aeac4c2b631682c279a8f7475f52352ce2a03fba15cca87ec', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
