# PMC11112346 · Eqs. 2–5, Fig. 2 and Figs. 3–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11112346/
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

x,y,K,F=s.symbols('x y K F',real=True)
for name,c,u,w,v in [('dual',4,1,-1,R(3,20)),('flip',2,-1,1,R(7,5))]:
    V=x**4+y**4-y**3+c*x*x*y+u*y*y+F*x+w*K*y
    X,Y=[s.diff(V,i).subs(F,0) for i in (x,y)]
    A=Y.subs(x,0)
    B=Y.subs(x*x,-c*y/2)
    D=s.hessian(V,(x,y))
    check(name+' critical x',X,2*x*(2*x*x+c*y))
    check(name+' critical y',B,A-c*c*y/2)
    check(name+' on-axis determinant',D.det().subs(x,0),2*c*y*s.diff(A,y))
    check(name+' off-axis determinant',s.expand(D.det()).subs(x**2,-c*y/2),-4*c*y*s.diff(B,y))
    for eq,n,lo,hi in [(A,1 if c==4 else 3,-s.oo,s.oo),(B,2 if c==4 else 1,-s.oo,0)]:
        P=s.Poly(eq.subs(K,v),y)
        check(name+' Sturm count '+str(eq),P.count_roots(lo,hi),n)
        assert s.discriminant(P.as_expr(),y)!=0
        intervals=P.intervals(eps=R(1,10000))
        checks.append(dict(name=name+' isolating intervals',ok=True,intervals=str(intervals)))
a=(3+s.sqrt(33))/12
threshold=s.simplify(-4*a**3+3*a**2+2*a)
check('fold derivative',12*a**2-6*a-2)
check('fold formula',threshold,(45+11*s.sqrt(33))/72)
H=4*y**3-3*y**2-2*y+K
check('fold factorization',H.subs(K,threshold),(y-a)**2*(4*y+8*a-3))
check('past fold',s.Poly(H.subs(K,R(31,20)),y).count_roots(0,s.oo),0)
check('dual after change',s.Poly(4*y**3-3*y**2+2*y+R(1,20),y).count_roots(-s.oo,0),1)

payload = dict(problem_id='geometrical-cell-fate-specification-mouse-01242dev202467', tool='SymPy', verified=True,
               source_sha256='430aef82dadb8dee2eab2b0dcf79105b0b82ff27e54dd86ce2572f0a6b263e44', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
