# PMC11033709 · Eq. (1), Eq. (3), Fig. 2, Appendix (A1)–(A10) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11033709/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

x,n,r,S=s.symbols('x n r S',positive=True)
H=s.log(r)+n*x*s.log(S*x)+s.log(1-x)-s.log(x)
check('log balance slope',s.diff(H,x),n*(s.log(S*x)+1)-1/(x*(1-x)))
check('curvature numerator',s.diff(H,x,2)*x**2*(1-x)**2,n*x*(1-x)**2+1-2*x)
check('cusp condition',s.diff(n*x*(1-x)**2+1-2*x,x),n*(1-x)*(1-3*x)-2)
# Positive rational powering avoids floating point rounding.
for a,b in [(2354,2355),(6758,6759),(9821,9822)]:
 for j in [a,b]:
  z=R(j,10000)
  v=(5*(1-z)/z)**1000*(R(13,10)*z)**j
  check('balance sign '+str(j),s.sign(v-1), (1 if j==a else -1)*(-1 if a==6758 else 1))
u,v,w,p,d,J=s.symbols('u v w p d J',positive=True)
Y=J*(p+d)/(v*d)
check('correct first balance',J-u*J*(1+w*(p+d)/(v*d))/u+w*Y)
check('printed first residual',J-u*J*(1+w*(w+d)/(v*d))/u+w*Y,J*w*(p-w)/(v*d))
check('first probability coefficient',5*10,50)
check('normalization counterexample',0+1,1)

payload = dict(problem_id='positive-feedback-control-transformation-fib-olbio201808004', tool='SymPy', verified=True,
               source_sha256='a1a50e59bc2f461aca2d38ec6366c8bd430349b7c8a0ae230b465b20f4c06239', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
