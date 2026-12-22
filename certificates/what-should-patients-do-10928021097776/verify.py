# 2102.05442 · Main theorem, Appendix Corollaries 1–3 and largest-concentration theorem, published p. 17
# https://arxiv.org/src/2102.05442
import hashlib, json
from pathlib import Path
import sympy as s
R=s.Rational
checks=[]
def eq(label,lhs,rhs=0):
    if s.simplify(lhs-rhs) != 0:
        raise AssertionError((label,lhs,rhs))
    checks.append(dict(name=label,ok=True,value=str(lhs)))
def test(label,prop,value=True):
    if not prop:
        raise AssertionError(label)
    checks.append(dict(name=label,ok=True,value=str(value)))

from itertools import product
a,p,b=s.symbols('a p b',positive=True)
q=1-p
def joint(fun,r):
    # Independent finite histories including two separated copies.
    return s.factor(sum(p**sum(w)*q**(len(w)-sum(w))*fun(w[:3])*fun(w[r:r+3])
                        for w in product([0,1],repeat=r+3)))
def boost(w):return w[0]*(1+b*(1-w[1]))
def triple(w):return w[0]*(1+(1-w[1])*(2-w[2]))
def moments(f,mean,label):
    v=[joint(f,r)-mean**2 for r in range(4)]
    eq(label+' independent histories',v[3])
    var=s.factor((1-a)/(1+a)*(v[0]+2*a*v[1]+2*a**2*v[2]))
    return v,var,s.factor(var+(1-mean)**2)
mu=p*(1+b*q)
v,var,loss=moments(boost,mu,'boost')
eq('lag one',v[1],-b*p**2*q*(1+b*q))
eq('lag two',v[2])
A=1-a+2*a**2*p*q
B=a*(2-p-a*p)
base=q*(1-a*(2*p-1))/(1+a)
eq('entire quadratic',loss,base+p*q/(1+a)*(A*b**2-2*B*b))
eq('single',loss.subs(b,0),base)
eq('double comparison',loss.subs(b,1)-base,p*q/(1+a)*(1-(5-2*p)*a+2*p*(2-p)*a*a))
eq('optimizer vs fractional',B-a*A,a*q*(1+a-2*p*a*a))
eq('global square',loss-loss.subs(b,B/A),p*q*A/(1+a)*(b-B/A)**2)
for r in [0,1,a,R(1,2)]:
    eq('mean for '+str(r),mu.subs(b,r),p*(1+r*q))
eq('single corrected CV squared',var.subs(b,0)/p**2,q*(1-a)/((1+a)*p))
eq('double corrected CV squared',(var/mu**2).subs(b,1),
   q*(1-a)*(4-3*p+p**2-2*p*(2-p)*a)/((1+a)*p*(2-p)**2))
vt,st,lt=moments(triple,1-q**3,'triple')
eq('triple polynomial',lt,q/(1+a)*(1-3*p*p+4*p+2*a**3*q*p**2*((p-3)*p+3)
   +2*a*a*p*p*((p-3)*p+3)+a*(1-2*p**3+11*p**2-14*p)))
z=s.symbols('z')
eq('geometric mean',p**2*s.diff(1/(1-z),z).subs(z,q),1)
eq('geometric second moment',p**2*s.diff(z*s.diff(1/(1-z),z),z).subs(z,q),(1+q)/p)
correct=2*q*(1-a)**2/(p*(1+a)*(1-a*q))
eq('all, sum over lag covariance',(1-a)/(1+a)*(2*q/p-2*a*q/(1-a*q)),correct)
wrong=2*q*(1-a)**2/((1+a)*(1-p*a*q))
for expr,target,name in [(correct,R(4,9),'renewal'),(wrong,R(4,21),'printed'),
                          (var.subs(b,0),R(1,12),'printed CV squared'),((var/mu**2).subs(b,0),R(1,3),'true CV squared')]:
    eq(name,expr.subs({a:R(1,2),p:R(1,2)}),target)
eq('triple peak versus double gap',3*(1+a)-2*(1+a+a*a),(1-a)*(1+2*a))
m,L=s.symbols('m L',positive=True)
cycle=1/p-2*m/(1-a*q)+m**2/(1-a*a*q)
best=(1-a*a*q)/(1-a*q)
eq('all causal gaps optimum',cycle-cycle.subs(m,best),(m-best)**2/(1-a*a*q))
eq('reset after a capped gap',a**3*m+(1-a)*m*(1+a+a**2),m)
eq('unconstrained stationary lower bound',p*cycle.subs(m,best),q*(1-a)**2/(1-a*q)**2)
eq('unconstrained peak cost',best-1,a*q*(1-a)/(1-a*q))
eq('threshold endpoints at 1/2',(A-2*B).subs(a,R(1,2)),-q*(3-p)/2)

payload=dict(problem_id='what-should-patients-do-10928021097776', tool='SymPy', verified=True,
             source_sha256='98f152f82dc5a7d9477f34f528f4eedf94bfeaacddc7c49266327ced5c7079dc',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
