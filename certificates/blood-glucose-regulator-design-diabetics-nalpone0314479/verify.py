# PMC11602081 · Eqs. (1)–(12), (16)–(39), Table 2 and Section 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11602081/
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

g1,g3,B,m0,d,V,r,q,k=map(R,['.0088','.0052','4.48','7.12','4','12','1.05','.61','.000112'])
check('G ratio',g1/g3,R(22,13))
check('mismatch with 1.59',g1/g3-R('1.59'),R(133,1300))
check('nominal gain correction',g1*B-g3*(g1/g3)*B)
check('printed switching margin at 4',g1*d-g3*m0,R('-.001824'))
check('initial derivative',g1*d/V,R(11,3750))
check('error at initial time',80-200,-120)
check('reported ARE corner gap',q-r*k**2,R('0.6099999868288'))
assert R('.605')>R('1.055')*R('.000113')**2
check('R outside reported search box',r-1,R('.05'))
check('sign ambiguity at -1',1-(-1),2)
check('auxiliary initial sign',g1*200+g3*50,R('2.02'))
x,z,a,c,h,b=s.symbols('x z a c h b',positive=True)
check('smoothed positive interval',x*(a*d-c*m0*z)/V-x*a*d/(2*V),x*(a*d-2*c*m0*z)/(2*V))
check('ideal both signs',(-x)*(c*h+a*b),-x*c*h-x*a*b)
check('disturbance square cost',r*(z+k*x)**2-(r*z**2+2*r*k*x*z+r*k**2*x**2))
check('forcing contribution',(x+c)**2-x**2,2*x*c+c**2)

payload = dict(problem_id='blood-glucose-regulator-design-diabetics-nalpone0314479', tool='SymPy', verified=True,
               source_sha256='a0bc2caaa513e08893925adb550cf1e045f2f748aaece57166098c7ad601dc8a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
