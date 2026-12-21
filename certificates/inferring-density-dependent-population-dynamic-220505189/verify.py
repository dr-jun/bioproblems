# arXiv:2205.05189 · Direct estimation, tau-leaping-step, Error Analysis of the Direct Estimation Method, lines 891–1063 · https://arxiv.org/abs/2205.05189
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

p,q,n,m2,m3,m4,h,r,K,u,a,b=s.symbols('p q n m2 m3 m4 h r K u a b')
var=p*(1-p)+q*(1-q)
check('binomial branch involution',var.subs({p:1-q,q:1-p},simultaneous=True),var)
check('net difference',(1-q)-(1-p),p-q)
check('sum ambiguity',2*var+(p-q)**2,2*(p+q)-(p+q)**2)
check('two observation Bernoulli counterexample',R(1,4)*(1-R(1,4))*(1-2*R(1,4))/2,R(3,64))
check("sample variance identity",((n-1)**2*m4+((n-1)**3+2*(n-1))*m2**2)/(n*(n-1)**2)-m2**2,(m4-(n-3)/(n-1)*m2**2)/n)
check('contrast of sampling variances',(a+b+2*m3/n)/(4*h**2)-(a+b-2*m3/n)/(4*h**2),m3/(n*h**2))
check('uniform quadratic bias',s.integrate(r*(a+u)*(1-(a+u)/K),(u,-b/2,b/2))/b-r*a*(1-a/K),-r*b**2/(12*K))

payload = dict(problem_id='inferring-density-dependent-population-dynamic-220505189', tool='SymPy', verified=True,
               source_sha256='198302048213e4c5c6be1fbfca61cd77fec44888d47ab90150a37f9b7c46cbf7', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
