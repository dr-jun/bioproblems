"""Independent mathematical checks. PMC13048877, Eqs. (1)–(13), Figs. 1–4, WiDr parameters."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

p,q,x,t,M,H,P,R,r,n,k=s.symbols('p q x t M H P R r n k',positive=True)
u=(1+q*x*t)*s.exp(-(p+q)*x*t)
haz=(p+q)*x-q*x/(1+q*x*t)
same('single slope',s.diff(u,t),-haz*u)
same('log curvature',s.diff(s.log(u),t,2),-(q*x/(1+q*x*t))**2)
same('sensitivity',s.diff(u,x),-t*(p+(p+q)*q*x*t)*s.exp(-(p+q)*x*t))
same('initial second derivative',s.diff(u,t,2).subs(t,0),(p*p-q*q)*x*x)
a,b,h,g,c,d=s.symbols('a b h g c d',positive=True)
same('mixture curvature identity',(a+b)*(a*(h*h-c)+b*(g*g-d))-(a*h+b*g)**2,
     a*b*(h-g)**2-(a+b)*(a*c+b*d))
raw=(H+M*P)/(H+P)
fix=(M*H+P)/(H+P)
same('printed anoxia',raw.subs(P,0),1)
same('corrected anoxia',fix.subs(P,0),M)
same('corrected air limit',s.limit(fix,P,s.oo),1)
same('corrected midpoint',fix.subs(P,H),(M+1)/2)
same('corrected trend',s.diff(fix,P),H*(1-M)/(H+P)**2)
profile=P+k*(r**2-R**2+2*n**3*(1/r-1/R))
same('surface',profile.subs(r,R),P)
same('no inward flux',s.diff(profile,r).subs(r,n),0)
same('radial Poisson',s.diff(r**2*s.diff(profile,r),r),6*k*r**2)
same('core cubic',profile.subs(r,n),P-k*(R-n)**2*(R+2*n)/R)
same('critical radius polynomial',s.diff((1-x)**2*(1+2*x),x),-6*x*(1-x))
same('shell midpoint defect',((r+d)**3-r**3)/3-d*(r+d/2)**2,d**3/12)
same('printed one shell at zero dose',3*(Q(1,2))**2,Q(3,4))
same('invariant corrected weights',(x**3-n**3+R**3-x**3)/(R**3-n**3),1)
a0=Q(1,25)
q0=Q(7,10)
xx=Q(25,86)
check('WiDr initial curvature upper bound',a0**2<q0**2*xx**2)
def sign_at(t0):
    f=(u.subs({x:1,p:a0,q:q0})+u.subs({x:xx,p:a0,q:q0}))/2
    return (f*s.diff(f,t,2)-s.diff(f,t)**2).subs(t,t0).evalf(50)
for t0,sgn in [(0,-1),(6,1),(40,-1)]:
    check('two equally weighted regions at '+str(t0),sgn*sign_at(t0)>0)

report = dict(problem_id="shape-radiation-survival-curve-i101002mp70425", tool="sympy-"+s.__version__, verified=True,
              source_sha256="241e1284dd633ef7203e5e8269826af01ea4612c138224f6205daf67782f53ad", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
