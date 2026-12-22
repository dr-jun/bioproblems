# PMC4136825 · Eq. (1), Figs. 1D, 3A–B, 4–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4136825/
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

x,y,t=s.symbols("x y t")
h=x**4/(1+x**4)
def sign_at(expr,l,r):
    n,d=s.cancel(expr).as_numer_denom()
    for p in [n,d]:
        assert s.Poly(p,x).count_roots(l,r)==0
    return s.sign(expr.subs(x,l))
for A,B,l,r,sg in [(R(2,5),None,R('.68744'),R('.68745'),-1),
                   (s.Integer(1),None,R('.58839'),R('.58840'),1),
                   (None,s.Integer(2),R('1.60767'),R('1.60768'),1)]:
    if B is None:
        B=x+(x-A)*x**4
        ctrl=B
    else:
        A=x+(x-B)/x**4
        ctrl=A
    anti=(A+B)*h.diff(x)-1
    sym=(A-B)*h.diff(x)-1
    cubic=(A+B)*(h.diff(x,3)/6-(A-B)*h.diff(x,2)**2/(2*sym))
    check('symmetric equilibrium '+str(l),A*h+B*(1-h)-x)
    check('pitchfork count in '+str(l),s.Poly(s.cancel(anti).as_numer_denom()[0],x).count_roots(l,r),1)
    check('symmetric mode '+str(l),sign_at(sym,l,r),-1)
    check('control derivative '+str(l),sign_at(s.diff(ctrl,x),l,r),1)
    check('orientation '+str(l),sign_at(s.diff(anti,x),l,r),1 if l<1 else -1)
    check('reduced cubic '+str(l),sign_at(cubic,l,r),sg)
for A in [R(2,5),s.Integer(1)]:
    y1=A+t+(A**2-t**2)/t*h-A*x/t
    P=s.cancel(x-A*h-t/(1+y1**4)).as_numer_denom()[0]
    q=next(f for f,j in s.factor_list(P)[1] if s.degree(f,x)==20)
    disc=s.discriminant(q,x)
    counts={s.degree(p,t):s.Poly(p,t).count_roots(0,s.oo) for p,j in s.factor_list(disc)[1] if s.degree(p,t)>1}
    assert counts=={8:1,32:(0 if A<1 else 2)}
    if A==1:
        p=next(f for f,j in s.factor_list(disc)[1] if s.degree(f,t)==32)
        check('pair fold interval',s.Poly(p,t).count_roots(R('.50198'),R('.50199')),1)
    for point,expected in [(R(1,2),0),(R(53,100),4 if A==1 else 0),(R(3,5),2 if A==1 else 0),(R(6,5),2)]:
        check('off diagonal '+str((A,point)),s.Poly(q.subs(t,point),x).count_roots(0,s.oo),expected)
# Figs. 4 to 6. The parameter t is twice a1, H is twice a0.
for H,b,limits,samples,counts in [
    (2,R(2,5),[117958,822042,1177958,1882042],[0,R(1,2),1,R(3,2),2],[1,3,1,3,1]),
    (2,R(3,5),[789620,1210380],[0,1,2],[1,3,1]),
    (8,1,[449751,1754015,6245985,7550249],[0,1,4,7,8],[1,3,5,3,1])]:
 A=t;B=H-t
 y1=B+b+(A*B-b**2)/b*x**4/(1+x**4)-B*x/b
 q=s.Poly(s.cancel(x-A*h-b/(1+y1**4)).as_numer_denom()[0],x,t).primitive()[1]
 assert q.degree_list()==(25,9)
 # Discriminant degree at most 48*9. Use 433 integer evaluations.
 def disc_at(i):
    pol=s.Poly.from_list([v.eval(i) for v in coeffs],x)
    return pol.discriminant()
 coeffs=[s.Poly(c,t) for c in s.Poly(q.as_expr(),x).all_coeffs()]
 fac=s.Poly((H-t)**12*(t*(H-t)-b**2)**48,t)
 values=[disc_at(i) for i in range(9,442)]
 vals=[v/fac.eval(i) for i,v in enumerate(values[:113],9)]
 out=s.Poly(0,t,domain='QQ'); base=s.Poly(1,t,domain='QQ')
 for i in range(113):
    out+=base.mul_ground(vals[0]/s.factorial(i))
    base*=s.Poly(t-9-i,t,domain='QQ')
    vals=[u-v for v,u in zip(vals,vals[1:])]
 assert all(out.eval(i)*fac.eval(i)==v for i,v in enumerate(values,9))
 f=out.primitive()[1]
 assert f.degree()==112 and f.gcd(f.diff()).degree()==0
 isol=f.intervals(sqf=True,eps=R(1,10**7),inf=0,sup=H)
 assert len(isol)==len(limits)
 for (l,r),target in zip(isol,limits):
    assert R(target-2,10**6)<l<=r<R(target+2,10**6)
 for c,n in zip(samples,counts):
    eq=s.Poly(q.as_expr().subs(t,c),x)
    check('Fig fold section '+str((H,b,c)),eq.count_roots(0,s.oo),n)

payload = dict(problem_id='exploring-mechanisms-differentiation-dediffe-nalpone0105216', tool='SymPy', verified=True,
               source_sha256='36007baeb498cf6a8b36f7657231c696a52006afcb20a9ff4f61a71505451004', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
