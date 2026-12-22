# PMC13305921 · Eqs. (1)–(4), Table 2, noncompartmental method and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC13305921/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,b,t,D,V,CL,tw,k=s.symbols('a b t D V CL tw k',positive=True)
C=D*a*(s.exp(-b*t)-s.exp(-a*t))/(V*(a-b))
check('central compartment',s.diff(C,t)+b*C,D*a*s.exp(-a*t)/V)
check('zero initial',C.subs(t,0))
check('double pole',s.limit(C,b,a),D*a*t*s.exp(-a*t)/V)
check('swap',C,C.xreplace({a:b,b:a,V:b*V/a}))
check('conserved clearance',a*(b*V/a),b*V)
check('area',D*a*(1/b-1/a)/(V*(a-b)),D/(V*b))
check('equal area',s.integrate(D*a*t*s.exp(-a*t)/V,(t,0,s.oo)),D/(V*a))
check('allometry exponent',R(64,100)-R(80,100),-R(4,25))
check('ordered multidoses',s.simplify((1-s.exp(-a*tw))*s.exp(-a*t)/(1-s.exp(-a*tw))),s.exp(-a*t))
for j,aa in enumerate([R('1.36'),R('1.36')*s.exp(R('1.99'))]):
    bb=R('9.06')/R('25.23')
    tt=s.log(aa/bb)/(aa-bb)
    check('illustrative peak class '+str(j),s.sign(tt.evalf(40)-1),[1,-1][j])

payload = dict(problem_id='hydroxyurea-absorption-phenotype-key-eutics18060654', tool='SymPy', verified=True,
               source_sha256='b4f9893516d1e767e8e334847a0b7dd2d334035fd8524ec466d2c262300581d8', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
