# PMC5479053 · Eqs. (7)–(14), Fig. 2 A–C · https://pmc.ncbi.nlm.nih.gov/articles/PMC5479053/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,g,t,n,y=s.symbols('a g t n y')
P=(n-a)*(g+n*n)-n*n
D=s.discriminant(P,n)
mid=-a*a+R(5,2)*a+R(1,8)
check('discriminant',D,4*g*((R(1,4)-2*a)**3-(g-mid)**2))
check('printed cusp is not fold',D.subs({a:R(1,8),g:R(27,64)**2}),-R(729,1024)*(R(729,4096)-R(27,64))**2)
check('correct cusp',P.subs({a:R(1,8),g:R(27,64)}),(n-R(3,8))**3)
check('fold parameter',P.subs({a:t-2*t*t,g:4*t*(1-t)**3,n:2*t*(1-t)}))
check('fold derivative',s.diff(P,n).subs({a:t-2*t*t,g:4*t*(1-t)**3,n:2*t*(1-t)}))
check('allele loss',P.subs({a:R(1,10),g:R(1331,3600)}),(n-R(11,60))*(n-R(11,30))*(n-R(11,20)))
check('wild type one real root',s.sign(D.subs({a:R(1,10),g:R(1331,14400)})),-1)
check('zero basal',P.subs(a,0),n*(n*n-n+g))
check('fold at zero basal',P.subs({a:0,g:R(1,4)}),n*(n-R(1,2))**2)
check('equal gene drivers cancel',(a+y-n)-(a+y-t),t-n)

payload = dict(problem_id='nanog-fluctuations-embryonic-stem-cells-6jbpj201705005', tool='SymPy', verified=True,
               source_sha256='2f1fc94bca20ef8e4641555b7f90662eee20da2f06833188e43810802b24d413', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
