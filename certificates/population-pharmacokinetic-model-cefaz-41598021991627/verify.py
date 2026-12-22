# PMC8492877 · PK simulations, Tables 2–3, Figs. 4–5
# https://pmc-oa-opendata.s3.amazonaws.com/PMC8492877.1/PMC8492877.1.xml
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

a,b,c,x,t=s.symbols('a b c x t',positive=True)
F=x*x-(a+b+c)*x+a*c
eq('interlacing at initial decay',F.subs(x,a+b),-b*c)
eq('interlacing at peripheral rate',F.subs(x,c),-b*c)
eq('discriminant',(a+b+c)**2-4*a*c,(a+b-c)**2+4*b*c)
u,v=s.symbols('u v',positive=True)
w=(a+b-v)/(u-v)
Y=w*s.exp(-u*t)+(1-w)*s.exp(-v*t)
eq('bolus amplitude',Y.subs(t,0),1)
eq('bolus derivative',Y.diff(t).subs(t,0),-a-b)
eq('central elimination ODE',Y.diff(t,2)+(u+v)*Y.diff(t)+u*v*Y)
eq('free threshold',20*(1-R(80,100)),4)
eq('doubling on both sides of the second bolus',4000*x+2000*t,2*(2000*x+1000*t))
# Rational enclosures for positive inputs. Round each primitive outwards.
N=10**12
def grid(z):
    i=s.floor(N*z)
    return R(i,N),R(i+1,N)
def root(y,k):
    i=int(s.integer_nthroot(int(y*N**k),k)[0])
    assert (R(i,N)**k<=y<R(i+1,N)**k)
    return R(i,N),R(i+1,N)
def negexp(z):
    # alternating Taylor through orders 15/16 on [0,1], then repeated squaring
    assert 0<=z<=32
    term=total=s.Integer(1)
    for j in range(1,17):
        term*=(-z/32)/j
        total+=term
    lo,hi=total-term,total
    assert 0<lo<=hi
    return grid(lo)[0]**32,grid(hi)[1]**32
V,Q,W=R(52,10),R(109,10),R(456,100)
B,C=Q/V,Q/W
for kidney in [30,60,90,120]:
    l,h=root(R(kidney,80)**79,100)
    A0,A1=[i*R(286,100)/V for i in (l,h)]
    p,q=A0+B+C,A1+B+C
    d0=root(p*p-4*A1*C,2)[0]
    d1=root(q*q-4*A0*C,2)[1]
    u0,u1=(p+d0)/2,(q+d1)/2
    v0,v1=(p-d1)/2,(q-d0)/2
    w0,w1=(A0+B-v1)/d1,(A1+B-v0)/d0
    test('positive roots and weights '+str(kidney),0<v0<=v1<u0<=u1 and 0<w0<=w1<1)
    for end in [R(201,100),s.Integer(4)]:
        low=2000/V*(w0*negexp(end*u1)[0]+(1-w1)*negexp(end*v1)[0])
        high=2000/V*(w1*negexp(end*u0)[1]+(1-w0)*negexp(end*v0)[1])
        bounds=(s.floor(low*1000),s.ceiling(high*1000))
        test(f'typical endpoint ×1000, CrCL={kidney}, t={end}',20<low<=high<360 and bounds[1]-bounds[0]<=2,bounds)
test('initial total above reference, not duration',2000/V>360,2000/V)

payload=dict(problem_id='population-pharmacokinetic-model-cefaz-41598021991627', tool='SymPy', verified=True,
             source_sha256='8be9e4983b6020b87aee691f67692635b42503fac8bd7a96e51d6e113b2a9873',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
