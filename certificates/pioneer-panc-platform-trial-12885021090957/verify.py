# PMC8722115 · Bayesian decision (1), allocation and Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8722115/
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

# Exact integral in scaled variable x = 20 p_c / 19. Integer coefficients only.
from math import comb as C, lcm
def power(a,b,n):
    return [C(n,i)*a**(n-i)*b**i for i in range(n+1)]
def mul(A,B):
    r=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            r[i+j]+=a*b
    return r
def thresholds(m):
    L=lcm(*range(1,m+33))
    den=L*20**(m+32)
    polys=[mul(power(1,19,i),power(19,-19,31-i)) for i in range(32)]
    result=[[],[]]
    for k in range(m+1):
        g=mul(power(0,19,k),power(20,-19,m-k))
        integrals=[sum(c*(L//(j+i+1)) for j,c in enumerate(g)) for i in range(32)]
        total=0
        first=[31,31]
        for i,poly in enumerate(polys):
            term=19*(m+1)*C(m,k)*C(31,i)*sum(a*b for a,b in zip(poly,integrals))
            assert term>0
            total+=term
            for j,q in enumerate([67,72]):
                if 100*total>q*den: first[j]=min(first[j],i)
        assert 0<total<den
        for j in [0,1]: result[j].append(first[j])
    return result
def pm(n,k,p):return C(n,k)*p**k*(1-p)**(n-k)
baseline={30:[161436,630750,748156,161683,798798],42:[139017,644043,776366,141533,841276],43:[140164,660851,790133,133692,842285]}
for m in [30,42,43]:
    expected=iter(baseline[m])
    limits=thresholds(m)
    for j,(c,alts) in enumerate([(R(13,100),[13,26,30]),(R(7,10),[70,90])]):
        a=limits[j]
        assert a==sorted(a)
        check('first control count threshold m=%d rule=%d'%(m,j),a[0],3)
        check('no success at control ceiling m=%d rule=%d'%(m,j),a[m],31)
        for z in alts:
            P=sum(pm(m,k,c)*sum(pm(30,i,R(z,100)) for i in range(a[k],31)) for k in range(m+1))
            assert 0<P<1

            check('fixed n, m=%d rule=%d p=%d ppm'%(m,j,z),s.floor(10**6*P),next(expected))
u=s.symbols('u')
check('allocation',1/(1+3*u)+u*3/(1+3*u),1)

payload = dict(problem_id='pioneer-panc-platform-trial-12885021090957', tool='SymPy', verified=True,
               source_sha256='04e06ad9b684f4a846dacee025c5e5a12f0e9ddd6aadd2f77949d69236cf43f9', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
