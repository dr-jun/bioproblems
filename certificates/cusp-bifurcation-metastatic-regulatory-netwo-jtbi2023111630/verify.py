# PMC11132523 · Analytical methods, Eq. 1, numerical approach, Figs. 3–5 and Supplementary Fig. 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11132523/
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

# x=B, w=k^3.  V is the equilibrium value of rho^5.
x,w = s.symbols('B w')
z = (20*w+x**3/50)/(w+x**3)-x
V = (200000*x/((1+200*x)*z)-1)/(32*(1+x)**5)
q,den = s.cancel(V.diff(x)).as_numer_denom()
check("positive denominator",den,32*(x+1)**6*(200*x+1)**2*(50*w*x-1000*w+50*x**4-x**3)**2)
S = s.subresultants(q,q.diff(x),w)
a,b = s.Poly(S[-2],w).all_coeffs()
F = s.Poly(S[-1],x).exquo(s.Poly(x**10*(200*x+1),x)).primitive()[1]
check('degree',F.degree(),13)
check('simple resultant roots',s.gcd(F,F.diff()).degree(),0)
check('leading coefficient in w never lost at resultant root',s.gcd(F,s.Poly(q,w).LC()).degree(),0)
check('linear subresultant coefficient',s.gcd(F,a).degree(),0)
W = s.cancel(-b/a)
check('elimination Q',s.rem(s.cancel(q.subs(w,W)).as_numer_denom()[0],F.as_expr(),x))
check('elimination derivative',s.rem(s.cancel(q.diff(x).subs(w,W)).as_numer_denom()[0],F.as_expr(),x))
def positive_intervals(poly):
    return s.intervals(poly,inf=0,eps=R(1,10**26))
roots = positive_intervals(F)
check('positive algebraic candidates',len(roots),2)

def bounds(expr,box):
    # Exact monomial bounds, used only for nonnegative input boxes.
    def poly_range(poly):
        lo=hi=s.S.Zero
        for powers,coef in s.Poly(poly,*box).terms():
            low,high=coef,coef
            for (l,h),n in zip(box.values(),powers):
                assert 0<=l<=h
                low*=l**n
                high*=h**n
            lo+=min(low,high)
            hi+=max(low,high)
        return lo,hi
    num,d=s.cancel(expr).as_numer_denom()
    left,right=poly_range(d)
    if left<=0<=right: raise ValueError('zero denominator')
    c=[u/v for u in poly_range(num) for v in (left,right)]
    return min(c),max(c)
def between(name,interval,l,h):
    low,high=interval
    if not l<low<=high<h: raise AssertionError((name,float(low),float(high)))
    checks.append(dict(name=name, lower=str(l),upper=str(h),ok=True))

X=roots[0][0]
between('B',X,R('0.04350104547'),R('0.04350104548'))
between('unphysical w',bounds(W,{x:roots[1][0]}),-70000,-60000)
U=bounds(W,{x:X})
box={x:X,w:U}
between('cube of k',U,R('.13435268879')**3,R('.13435268880')**3)
between('z',bounds(z,box),19,20)
between('rho^5',bounds(V,box),R('1.02807145693')**5,R('1.02807145694')**5)
between('Q_BB',bounds(q.diff(x,2),box),0,10**18)
between('Q_w',bounds(q.diff(w),box),-10**18,0)
# d rho/d k = 3 k^2 V_w / (5 rho^4)
v0,v1=bounds(V.diff(w),box)
between('tangent',(3*R('.13435268880')**2*v0/(5*R('1.02807145693')**4),
                   3*R('.13435268879')**2*v1/(5*R('1.02807145694')**4)),
        R('-.154229464'),R('-.154229463'))
for K in [R(13,100),R(131,1000),R(14,100),10,20]:
    points=positive_intervals(q.subs(w,K**3))
    check('fold count k='+str(K),len(points),0 if K<R('.134') else 2)
    for i,(ix,mul) in enumerate(points):
        check('simple fold',mul,1)
        B={x:ix,w:(K**3,K**3)}
        between('z at fold',bounds(z,B),0,20)
        lo,hi=bounds(V,B)
        if not lo>0: raise AssertionError('rho')
        n=int(lo**R(1,5)*10**7)
        between('rho^5 at k='+str(K)+' fold '+str(i),(lo,hi),R(n,10**7)**5,R(n+1,10**7)**5)
        checks[-1]['rho_interval']=[str(R(n,10**7)),str(R(n+1,10**7))]
check('toggle determinant at 1.99',1-(R(199,100)/2)**2,R(399,40000))
check('toggle determinant at 2',1-(R(2)/2)**2)

payload = dict(problem_id='cusp-bifurcation-metastatic-regulatory-netwo-jtbi2023111630', tool='SymPy', verified=True,
               source_sha256='d7cf44efc34c0f3f99b41728ace43d154da2afdde9a6b5914549cedd88f63c4b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
