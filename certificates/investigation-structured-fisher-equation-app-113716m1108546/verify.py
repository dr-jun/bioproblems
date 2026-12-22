# PMC6326591 · Eqs. (1)–(7), Theorem 1, Eqs. (18) and (20)–(25) · https://pmc.ncbi.nlm.nih.gov/articles/PMC6326591/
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

D1,D2,L1,L2,K,U,V,X,Y=s.symbols('D1 D2 L1 L2 K U V X Y')
rhs=D1*X+D2*Y+(L1*U+L2*V)*(1-(U+V)/K)
check('integrated equation',rhs,D1*(X+Y)+L1*(U+V)*(1-(U+V)/K)+(D2-D1)*Y+(L2-L1)*V*(1-(U+V)/K))
check('flat test',rhs.subs({U:0,V:K/2,X:0,Y:0})-rhs.subs({U:K/2,V:0,X:0,Y:0}),(L2-L1)*K/4)
check('curved test',rhs.subs({U:0,V:K/2,X:0,Y:1})-rhs.subs({U:K/2,V:0,X:1,Y:0}),D2-D1+(L2-L1)*K/4)
m,a,t,z=s.symbols('m a t z',real=True)
h=m*s.exp(t)/(1-m+m*s.exp(t))
g=lambda v:v*(1-v)
check('activation',s.diff(h,t),g(h))
check('Jacobian',s.diff(h,m)*g(m),g(h))
check('correct transport density',s.factor(g(m)/g(h))*s.diff(h,m),1)
check('printed (23) at initial midpoint',(g(m)/h).subs({m:R(1,2),t:0}),R(1,2))
check('unit mass',s.integrate(6*g(m),(m,0,1)),1)
w=(1+s.exp(z/s.sqrt(6)))**-2
check('one normalized-speed example',s.diff(w,z,2)+5/s.sqrt(6)*s.diff(w,z)+w*(1-w))
check('two phases',w.subs(z,0)-w.subs(z,s.sqrt(6)*s.log(2)),R(5,36))
v,vp,w,wp,c=s.symbols('v vp W Wp c')
check('Wronskian derivative',(-c*vp-v*(1-w))*w-v*(-c*wp-w*(1-w)),-c*(vp*w-v*wp))

payload = dict(problem_id='investigation-structured-fisher-equation-app-113716m1108546', tool='SymPy', verified=True,
               source_sha256='a55031ab8680fbfc6526b2a032e8ca7cea08d6504df49dccce898eea94231b80', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
