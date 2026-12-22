# 2311.03102 · arXiv LaTeX eq:p to eq:kinematic_bc, UrForVy, Vy and V0
# https://arxiv.org/src/2311.03102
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

r,k,m=s.symbols('r k m',positive=True)
y,z,i=s.symbols('y z i',real=True)
E=lambda k:s.exp(k*y)
g=(E(k)-k/r*E(r))/(k**2-r**2)
h=(y-1/r)*E(r)/(2*r)
eq('removable limit',s.limit(g,k,r),h)
for mode,w,d in [('regular',g,k),('resonant',h,r)]:
    eq(mode+' operator',w.diff(y,2)-r**2*w,E(d))
    eq(mode+' traction',w.diff(y).subs(y,0))
    eq(mode+' speed',w.subs(y,0),-1/(r*(d+r)))
    eq(mode+' decay',s.limit(w,y,-s.oo))
v=z*E(r)/(m*r)+(2*z*g.subs(k,2)-i*g.subs(k,1))/m
eq('published away from roots',v,z*(2*E(2)-r*E(r))/(m*(4-r**2))+i*(E(r)/r-E(1))/(m*(1-r**2)))
eq('transport',v.subs(y,0),z/(m*(2+r))+i/(m*r*(1+r)))
for a in [1,2]:
    W=(z*E(r)/(m*r)+(2*z*(h if a==2 else g.subs(k,2))-i*(h if a==1 else g.subs(k,1)))/m).subs(r,a)
    eq('stress '+str(a),m*W.diff(y).subs(y,0),z)
    eq('force '+str(a),m*(W.diff(y,2)-a**2*W),2*z*E(2)-i*E(1))
    eq('front '+str(a),W.subs(y,0),z/(m*(2+a))+i/(m*a*(1+a)))

payload=dict(problem_id='bifurcation-finger-like-structures-traveling-231103102', tool='SymPy', verified=True,
             source_sha256='9f003575c640b1f395a950dfe178365e67744e9c86a02e3c53cbfb771a6abff5',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
