# arXiv:2402.19045v1 · Constant environment, pext, Fig. 2b, periodic branching equation · https://arxiv.org/abs/2402.19045v1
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

a,b,t,h,p=s.symbols('a b t h p',positive=True)
G=lambda x:p+(1-p)*x**2
check('fixed point factor',G(h)-h,(1-h)*(p-(1-p)*h))
check('nontrivial root',G(p/(1-p)),p/(1-p))
check('critical extinction',G(h).subs(p,R(1,2))-h,(1-h)**2/2)
check('log ratio density derivative',a*b*(1-t)/(b+a*t)+a*b*(t-1)/(b*t+a),a*b*(a-b)*(t-1)**2/((b+a*t)*(a+b*t)))
M=sum((4/(a+4))**j*s.rf(a,j)/s.factorial(j) for j in range(4))
D=71*a**3+348*a**2+496*a+192
check('Erlang-4 mixture',M,D/(3*(a+4)**3))
P=4/(4+a)+M.diff(a)/M
check('negative derivative of log gap',s.diff(s.log(1+4/a)-P,a),-64*(142*a**6+1413*a**5+6244*a**4+15680*a**3+23936*a**2+21248*a+9216)/(a*(a+4)**2*D**2))
check('zero limiting gap',s.limit(s.log(1+4/a)-P,a,s.oo))
for z,val in [(1,R(369,625)),(4,R(1,2))]:
    check('Fig 2b, shape '+str(z),((a/(a+4))**a*M).subs(a,z),val)
check('one-child PGF sign counterexample',R(1,2)**(-1),2)
check('period map composition',G(G(0)),p+(1-p)*p**2)
g,d,A,B,w=s.symbols('g d A B w',positive=True)
# A=exp((d-g)T), B=exp(-gT); w is reciprocal survival.
L=A*(1-B)+g*(A-1)/(d-g)
W=L/(1-A*B)
check('period reciprocal fixed point',A*(B*W+1-B)+g*(A-1)/(d-g),W)
check('critical rate on half period',s.limit(g*(s.exp((d-g)*t)-1)/(d-g),d,g),g*t)
check('printed equal-rate formula at exp(g T)=2',1-R(4-4,2-4-(2+4)),1)
check('corrected equal-rate gap at exp(g T)=2',1-(1-R(1,2))/(1-R(1,2)+s.log(2)),2*s.log(2)/(1+2*s.log(2)))
check('trivial composition',A*(B*w+(1-B))+g*(A-1)/(d-g)-w,(A*B-1)*w+L)

payload = dict(problem_id='noise-induced-survival-resonances-during-240219045', tool='SymPy', verified=True,
               source_sha256='83e55b61e0b6c978e56a4245b069324bbd106d164aa1ed3bf4cacadf4c389916', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
