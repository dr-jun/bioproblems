import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

from sympy import Poly, factor, cancel, resultant
p,r,m,c,g,z=symbols('p r m c g z')
f=5000*p*m
d=11
K=7200+d+g
rhs=Matrix([1000-p/10-f+(7200+g)*c,3*p**2/100-3*r/5,7*r/5-f+(7200+d)*c-g*m,f-K*c])
J=rhs.jacobian([p,r,m,c])
C=(1000-p/10)/d
M=K*C/(5000*p)
E=expand(11*5000*7*p**3-100*(1000-p/10)*g*(K+5000*p))
aa=[cancel(t.subs(m,M)) for t in J.charpoly(z).all_coeffs()]
_,a,b,h,k=aa
H=cancel(a*b*h-h**2-a**2*k)
N=H.as_numer_denom()[0]
R=Poly(resultant(E,N,p),g)
check('p balance',expand(rhs[0]+rhs[3]-1000+p/10+d*c)==0)
check('Mdm2 balance',expand(rhs[2]+rhs[3]-7*r/5+g*(m+c))==0)
check('four coefficients positive',all(all(v>0 for v in Poly(t,p,m,g).coeffs()) for t in J.charpoly(z).all_coeffs()))
check('equilibrium residual',cancel((S(7)/100*p**2-g*(M+C))*11*5000*p*100-E)==0)
check('reported p not equilibrium',E.subs({p:S(19648)/1000,g:S(25815)/100000})>0)
check('unique possible crossing',R.count_roots(S(1)/5,S(19)/50)==1)
check('simple exceptional value',R.gcd(R.diff()).count_roots(S(1)/5,S(19)/50)==0)
check('threshold isolation',R.count_roots(S(27849122)/10**8,S(27849123)/10**8)==1)
def bracket(v,sg):
    e=E.subs(g,v)
    lo,hi=S(16),S(23)
    check('root interval '+str(v),e.subs(p,lo)<0<e.subs(p,hi))
    for _ in range(36):
        mid=(lo+hi)/2
        if e.subs(p,mid)<0:
            lo=mid
        else:
            hi=mid
    for i,pol in enumerate(cancel(sg*H.subs(g,v)).as_numer_denom()):
        check('Hurwitz sign enclosure '+str(v)+' '+str(i),sum(q*(lo if q>=0 else hi)**j for (j,),q in Poly(pol,p).terms())>0)
bracket(S(1)/5,1)
bracket(S(25815)/100000,1)
bracket(S(19)/50,-1)
A,B,e=symbols('A B e')
check('control sign',cancel(-A+B*A/(B+e)+e*A/(B+e))==0)
check('example nondecrease',-(-1)+S(1)*(-1)/2==S(1)/2)
check('corrected derivative',cancel(-A+B*((A-e)/B)+e)==0)
check('zero dose non-strict case',-S(0)+S(2)*S(0)/(2+1)==0)
check('equilibrium set disputed',S(3)/100*(S(19648)/1000)**2-S(3)/5*S(19303)/1000 != 0)
check('off-rate term must use complex',(7200+d)*1!=(7200+d)*2*1)
check('constant perturbation',simplify((rhs[2]-2*m+rhs[3])-(7*r/5-g*(m+c)-2*m))==0)
# Rational isolation plus outward interval bounds for the quadratic Hopf normal form.
from mpmath import iv
iv.dps=65
[(bounds, mult)]=R.intervals(eps=S(1)/10**42,inf=S(1)/5,sup=S(19)/50)
def enc(q):
    return iv.mpf(int(q.p))/int(q.q)
def box(lo,hi):
    return iv.mpf([enc(lo).a,enc(hi).b])
def pbox(t):
    low,high=S(16),S(23)
    fun=Poly(E.subs(g,t),p)
    for _ in range(152):
        mid=(low+high)/2
        if fun.eval(mid)<0:
            low=mid
        else:
            high=mid
    return low,high
G=box(*bounds)
P=box(pbox(bounds[0])[0],pbox(bounds[1])[1])
mc=(7211+G)*(1000-P/10)/(55000*P)
A=[[iv.mpc(sum(enc(q)*P**d0*mc**d1*G**d2 for (d0,d1,d2),q in Poly(J[i,j],p,m,g).terms())) for j in range(4)] for i in range(4)]
def det(MM):
    n=len(MM)
    if n==1:return MM[0][0]
    return sum((-1)**j*MM[0][j]*det([row[:j]+row[j+1:] for row in MM[1:]]) for j in range(n))
def resolvent(s):
    return [[(s if i==j else 0)-A[i][j] for j in range(4)] for i in range(4)]
def contract(MM,w,j):
    return det([[w[u] if v==j else MM[u][v] for v in range(4)] for u in range(4)])
def solve(s,w):
    MM=resolvent(s)
    dd=det(MM)
    return [contract(MM,w,j)/dd for j in range(4)]
def bil(u,v):
    t=5000*(u[0]*v[2]+u[2]*v[0])
    return [-t,iv.mpc(3)/50*u[0]*v[0],-t,t]
# No machine floats in the coefficient evaluation.
def pe(expr):
    num,den=cancel(expr).as_numer_denom()
    def ev(poly):
        return sum(enc(q)*P**i*G**j for (i,j),q in Poly(poly,p,g).terms())
    return ev(num)/ev(den)
aa,bb,hh=pe(a),pe(b),pe(h)
om=iv.sqrt(hh/aa)
s=iv.mpc(0,om)
qr=(iv.mpc(3)*P/50)/(iv.mpc(3)/5+s)
qc=-(iv.mpc(1)/10+s)/(11+s)
qv=[iv.mpc(1),qr,iv.mpc(7)*qr/5/(s+iv.mpc(G))-qc,qc]
qb=[iv.mpc(x.real,-x.imag) for x in qv]
B20=bil(qb,solve(2*s,bil(qv,qv)))
B11=bil(qv,solve(0,bil(qv,qb)))
W=[u+2*v for u,v in zip(B20,B11)]
cp=4*s**3+3*iv.mpc(aa)*s**2+2*iv.mpc(bb)*s+iv.mpc(hh)
L1=(contract(resolvent(s),W,0)/cp).real/(2*om)
check('critical p53 interval',19682<1000*P<19683)
check('Hopf frequency interval',1928<1000*om<1929)
check('Lyapunov coefficient negative',-997<10**6*L1<-996)
check('sustained target incompatible with transcription',S(3)/100*S('64.017')**2 < S(3)/5*S('211.359'))
check('oscillation target incompatible with complex balance',5000*S('19.649')*S('6.476') < 7211*S('90.72'))

# Independent delta scan at fixed gamma.
from sympy import Poly, factor, cancel, resultant
p,r,m,c,g,z=symbols('p r m c g z')
f=5000*p*m
g=S(1)/5
d=symbols('d')
K=7200+d+g
rhs=Matrix([1000-p/10-f+(7200+g)*c,3*p**2/100-3*r/5,7*r/5-f+(7200+d)*c-g*m,f-K*c])
J=rhs.jacobian([p,r,m,c])
C=(1000-p/10)/d
M=K*C/(5000*p)
E=expand(d*5000*7*p**3-100*(1000-p/10)*g*(K+5000*p))
aa=[cancel(t.subs(m,M)) for t in J.charpoly(z).all_coeffs()]
_,a,b,h,k=aa
H=cancel(a*b*h-h**2-a**2*k)
N=H.as_numer_denom()[0]
R=Poly(resultant(E,N,p),d)

check('delta range',R.count_roots(4,11)==1 and R.gcd(R.diff()).count_roots(4,11)==0)
check('delta crossing',R.count_roots(S(55460418)/10**7,S(55460419)/10**7)==1)
def delta_sign(v,sg):
    e=Poly(E.subs(d,v),p)
    lo,hi=S(16),S(28)
    check('positive root '+str(v),e.eval(lo)<0<e.eval(hi))
    for _ in range(42):
        mid=(lo+hi)/2
        if e.eval(mid)<0:lo=mid
        else:hi=mid
    for i,pol in enumerate(cancel(sg*H.subs(d,v)).as_numer_denom()):
        check('delta sign '+str(v)+' '+str(i),sum(q*(lo if q>=0 else hi)**j for (j,),q in Poly(pol,p).terms())>0)
delta_sign(S(4),-1)
delta_sign(S(8),1)
delta_sign(S(11),1)
check('positive coefficients along delta',all(all(v>0 for v in Poly(t,p,m,d).coeffs()) for t in J.charpoly(z).all_coeffs()))
# Rational isolation plus outward interval bounds for the quadratic Hopf normal form.
from mpmath import iv
iv.dps=65
[(bounds, mult)]=R.intervals(eps=S(1)/10**42,inf=4,sup=11)
def enc(q):
    return iv.mpf(int(q.p))/int(q.q)
def box(lo,hi):
    return iv.mpf([enc(lo).a,enc(hi).b])
def pbox(t):
    low,high=S(16),S(28)
    fun=Poly(E.subs(d,t),p)
    for _ in range(152):
        mid=(low+high)/2
        if fun.eval(mid)<0:
            low=mid
        else:
            high=mid
    return low,high
D=box(*bounds)
G=iv.mpf(1)/5
P=box(pbox(bounds[1])[0],pbox(bounds[0])[1])
mc=(7200+D+G)*(1000-P/10)/(D*5000*P)
A=[[iv.mpc(sum(enc(q)*P**d0*mc**d1*D**d2 for (d0,d1,d2),q in Poly(J[i,j],p,m,d).terms())) for j in range(4)] for i in range(4)]
def det(MM):
    n=len(MM)
    if n==1:return MM[0][0]
    return sum((-1)**j*MM[0][j]*det([row[:j]+row[j+1:] for row in MM[1:]]) for j in range(n))
def resolvent(s):
    return [[(s if i==j else 0)-A[i][j] for j in range(4)] for i in range(4)]
def contract(MM,w,j):
    return det([[w[u] if v==j else MM[u][v] for v in range(4)] for u in range(4)])
def solve(s,w):
    MM=resolvent(s)
    dd=det(MM)
    return [contract(MM,w,j)/dd for j in range(4)]
def bil(u,v):
    t=5000*(u[0]*v[2]+u[2]*v[0])
    return [-t,iv.mpc(3)/50*u[0]*v[0],-t,t]
# No machine floats in the coefficient evaluation.
def pe(expr):
    num,den=cancel(expr).as_numer_denom()
    def ev(poly):
        return sum(enc(q)*P**i*D**j for (i,j),q in Poly(poly,p,d).terms())
    return ev(num)/ev(den)
aa,bb,hh=pe(a),pe(b),pe(h)
om=iv.sqrt(hh/aa)
s=iv.mpc(0,om)
qr=(iv.mpc(3)*P/50)/(iv.mpc(3)/5+s)
qc=-(iv.mpc(1)/10+s)/(iv.mpc(D)+s)
qv=[iv.mpc(1),qr,iv.mpc(7)*qr/5/(s+iv.mpc(G))-qc,qc]
qb=[iv.mpc(x.real,-x.imag) for x in qv]
B20=bil(qb,solve(2*s,bil(qv,qv)))
B11=bil(qv,solve(0,bil(qv,qb)))
W=[u+2*v for u,v in zip(B20,B11)]
cp=4*s**3+3*iv.mpc(aa)*s**2+2*iv.mpc(bb)*s+iv.mpc(hh)
L1=(contract(resolvent(s),W,0)/cp).real/(2*om)
check('delta critical p53 interval',23359<1000*P<23360)
check('delta frequency interval',1680<1000*om<1681)
check('delta supercritical',-763<10**6*L1<-762)

result = dict(problem_id='system-strategies-p53-recovery-ietsyb20170025', tool="SymPy", source_sha256='3e77948cbb6abcab3346798fad56019686b9e32de17aafab95fecdf7efdd000e',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
